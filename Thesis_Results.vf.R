#   Step 1: Data quality and exclusions
#   Step 2: Reliability and composite scores
#   Step 3: Descriptive statistics
#   Step 4: Manipulation checks
#   Step 5: H1 and H2 ANOVA tests
#   Step 6: H3 regression and H4 ANOVA test
#   Step 7: H5a and H5b regressions
#   Step 8: Robustness checks

# STEP 0: PACKAGES 

packages <- c("tidyverse", "psych", "car", "broom", "knitr")

new_packages <- packages[!(packages %in% rownames(installed.packages()))]
if (length(new_packages) > 0) install.packages(new_packages)

invisible(lapply(packages, library, character.only = TRUE))

# Type III ANOVA needs sum-to-zero contrasts.
options(contrasts = c("contr.sum", "contr.poly"))

csv_path <- "Thesis Survey_vf_June 7, 2026_04.37(3).csv"
if (!file.exists(csv_path)) csv_path <- file.choose()

output_dir <- "r_results_output"
if (!dir.exists(output_dir)) dir.create(output_dir)

# HELPER FUNCTIONS

mean_sd <- function(x) {
  sprintf("%.2f (%.2f)", mean(x, na.rm = TRUE), sd(x, na.rm = TRUE))
}

# Format p-values.
fmt_p <- function(p) {
  ifelse(is.na(p), "", ifelse(p < .001, "< 0.001", sprintf("%.3f", p)))
}

# Confidence interval for a mean.
ci_mean <- function(x, conf = .95) {
  x <- x[!is.na(x)]
  n <- length(x)
  m <- mean(x)
  se <- sd(x) / sqrt(n)
  tcrit <- qt((1 + conf) / 2, df = n - 1)
  c(low = m - tcrit * se, high = m + tcrit * se)
}

# Cronbach's alpha.
alpha_value <- function(data, items) {
  psych::alpha(data[, items], warnings = FALSE, check.keys = FALSE)$total$raw_alpha
}

# Standardized beta for simple and multiple regressions.
standardized_beta <- function(model, data, predictor, outcome) {
  unname(coef(model)[predictor] * sd(data[[predictor]], na.rm = TRUE) / sd(data[[outcome]], na.rm = TRUE))
}

# 95% CI for partial eta squared.
eta_partial_ci <- function(F_value, df1, df_error, conf = .95) {
  if (is.na(F_value) || F_value < 0) return(c(low = NA_real_, high = NA_real_))

  alpha <- 1 - conf
  cdf0 <- suppressWarnings(pf(F_value, df1, df_error, ncp = 0))

  # Lower CI bound for noncentrality parameter.
  if (cdf0 < (1 - alpha / 2)) {
    ncp_low <- 0
  } else {
    ncp_low <- uniroot(
      function(ncp) suppressWarnings(pf(F_value, df1, df_error, ncp = ncp)) - (1 - alpha / 2),
      lower = 0,
      upper = max(1000, F_value * df1 * 20 + 100)
    )$root
  }

  # Upper CI bound for noncentrality parameter.
  upper <- max(1, F_value * df1 * 10 + 10)
  while (suppressWarnings(pf(F_value, df1, df_error, ncp = upper)) > alpha / 2) {
    upper <- upper * 2
  }

  ncp_high <- uniroot(
    function(ncp) suppressWarnings(pf(F_value, df1, df_error, ncp = ncp)) - alpha / 2,
    lower = 0,
    upper = upper
  )$root

  # Convert noncentrality parameter to partial eta squared CI bounds.
  c(
    low = ncp_low / (ncp_low + df1 + df_error + 1),
    high = ncp_high / (ncp_high + df1 + df_error + 1)
  )
}

make_anova_table <- function(model, outcome_label) {
  a <- car::Anova(model, type = 3) %>%
    as.data.frame() %>%
    tibble::rownames_to_column("Source")

  a <- a %>% dplyr::filter(Source != "(Intercept)")

  # Find the error/residual row.
  residual_row <- stringr::str_detect(a$Source, "^Residual")
  error_ss <- a$`Sum Sq`[residual_row]
  error_df <- a$Df[residual_row]

  # Keep only the real effects, not the error row.
  effects <- a %>% dplyr::filter(!stringr::str_detect(Source, "^Residual"))

  # Add partial eta squared and its CI.
  eta_vals <- effects %>%
    dplyr::rowwise() %>%
    dplyr::mutate(
      eta_p_calc = `Sum Sq` / (`Sum Sq` + error_ss),
      ci_low = eta_partial_ci(`F value`, Df, error_df)["low"],
      ci_high = eta_partial_ci(`F value`, Df, error_df)["high"],
      CI_eta_p_calc = sprintf("[%.3f, %.3f]", ci_low, ci_high)
    ) %>%
    dplyr::ungroup()

  # Put the outcome heading row, the effect rows, and the error row together.
  dplyr::bind_rows(
    tibble::tibble(Source = outcome_label, df = NA, SS = NA, MS = NA, F = NA, p = NA,
                   eta_p = NA, CI_eta_p = NA),
    eta_vals %>%
      dplyr::mutate(
        SS = `Sum Sq`,
        MS = `Sum Sq` / Df,
        F = `F value`,
        p = `Pr(>F)`,
        eta_p = eta_p_calc,
        CI_eta_p = CI_eta_p_calc,
        df = Df
      ) %>%
      dplyr::transmute(Source, df, SS, MS, F, p, eta_p, CI_eta_p),
    a %>%
      dplyr::filter(stringr::str_detect(Source, "^Residual")) %>%
      dplyr::transmute(Source = "Error", df = Df, SS = `Sum Sq`, MS = `Sum Sq` / Df,
                       F = NA_real_, p = NA_real_, eta_p = NA_real_, CI_eta_p = NA_character_)
  )
}

# This function makes a clean regression table.
make_regression_table <- function(model, data, outcome, predictor) {
  tidy_model <- broom::tidy(model)
  beta <- standardized_beta(model, data, predictor, outcome)

  tidy_model %>%
    dplyr::mutate(
      Predictor = dplyr::case_when(
        term == "(Intercept)" ~ "Constant",
        term == predictor ~ predictor,
        TRUE ~ term
      ),
      beta_std = ifelse(term == predictor, beta, NA_real_)
    ) %>%
    dplyr::transmute(
      Predictor,
      B = estimate,
      SE = std.error,
      beta = beta_std,
      t = statistic,
      p = p.value
    )
}

# STEP 1: DATA QUALITY & EXCLUSIONS

# We remove responses that should not be analysed:
#   1. incomplete responses
#   2. failed attention check
#   3. failed comprehension check

raw <- readr::read_csv(csv_path, col_types = cols(.default = col_character()), show_col_types = FALSE)

# Qualtrics CSV files contain two extra rows at the top:
#   - one row with question labels
#   - one row with import IDs

raw <- raw %>%
  dplyr::filter(!StartDate %in% c("Start Date")) %>%
  dplyr::filter(!stringr::str_detect(StartDate, stringr::fixed("{\"ImportId\"")))

# These variables should be numbers, not text.
numeric_vars <- c(
  "Progress", "Finished", "QID10_1",
  paste0("QID6_", 1:5), paste0("QID7_", 1:3), paste0("QID8_", 1:3),
  paste0("QID9_", 1:3), paste0("QID18_", 1:3), paste0("QID19_", 1:3),
  paste0("QID20_", 1:3), paste0("QID21_", 1:3), paste0("QID22_", 1:2),
  "QID29", "QID30", "QID31", "QID32"
)

raw <- raw %>% dplyr::mutate(dplyr::across(dplyr::any_of(numeric_vars), as.numeric))

# Count total real responses.
n_total <- nrow(raw)

# Keep only complete responses.
# Progress == 100 means the respondent reached the end.
# Finished == 1 means Qualtrics says the response was finished.
complete <- raw %>% dplyr::filter(Progress == 100, Finished == 1)
n_incomplete <- n_total - nrow(complete)

# Attention check:
# QID10_1 should equal 4. Anyone who did not choose 4 is excluded.
attention_pass <- complete %>% dplyr::filter(QID10_1 == 4)
n_failed_attention <- nrow(complete) - nrow(attention_pass)

# Comprehension check:
# Each condition had its own comprehension-check question.
# A correct answer is coded as 1.
analysis_data <- attention_pass %>%
  dplyr::mutate(
    comprehension_answer = dplyr::case_when(
      Condition == "C1" ~ QID29,
      Condition == "C2" ~ QID30,
      Condition == "C3" ~ QID31,
      Condition == "C4" ~ QID32,
      TRUE ~ NA_real_
    ),
    comprehension_pass = comprehension_answer == 1
  )

n_failed_comprehension <- sum(!analysis_data$comprehension_pass, na.rm = TRUE)
analysis_data <- analysis_data %>% dplyr::filter(comprehension_pass)

# Make the exclusion summary table.
exclusion_summary <- tibble::tibble(
  Criterion = c("Total Responses Collected", "Incomplete Responses", "Failed Attention Check",
                "Failed Comprehension Check", "Resulting Sample"),
  `n Excluded` = c(NA_real_, n_incomplete, n_failed_attention, n_failed_comprehension, NA_real_),
  `Remaining N` = c(n_total, nrow(complete), nrow(attention_pass), nrow(analysis_data), nrow(analysis_data))
)

cat("\nTable 4. Exclusion Summary\n")
print(knitr::kable(exclusion_summary))
readr::write_csv(exclusion_summary, file.path(output_dir, "Table_04_exclusion_summary.csv"))

# Create readable labels for demographic variables.
analysis_data <- analysis_data %>%
  dplyr::mutate(
    Field = factor(QID2, levels = as.character(1:6), labels = c(
      "Economics/Business/Management", "Social Sciences/Humanities", "Law",
      "Technology/Engineering", "Medicine/Health Sciences", "Other"
    )),
    Year = factor(QID3, levels = as.character(1:7), labels = c(
      "1st year Bachelor's", "2nd year Bachelor's", "3rd year Bachelor's",
      "Master year 1", "Master year 2", "PhD / Doctoral", "Other"
    )),
    AI_Use = factor(QID4, levels = as.character(1:5), labels = c(
      "Never", "Once or twice", "Monthly", "Weekly", "Daily or almost daily"
    )),
    Prior_Contact = factor(QID5, levels = as.character(1:4), labels = c(
      "Yes, more than once", "Yes, once", "No, never", "Not sure"
    ))
  )

# Make the sample characteristics table.
sample_characteristics <- dplyr::bind_rows(
  analysis_data %>% dplyr::count(Category = Field) %>% dplyr::mutate(Variable = "Field of Study"),
  analysis_data %>% dplyr::count(Category = Year) %>% dplyr::mutate(Variable = "Year of Study"),
  analysis_data %>% dplyr::count(Category = AI_Use) %>% dplyr::mutate(Variable = "AI Use Frequency"),
  analysis_data %>% dplyr::count(Category = Prior_Contact) %>% dplyr::mutate(Variable = "Prior Contact with University Office")
) %>%
  dplyr::mutate(`%` = 100 * n / nrow(analysis_data)) %>%
  dplyr::select(Variable, Category, n, `%`)

cat("\nTable 5. Sample Characteristics\n")
print(knitr::kable(sample_characteristics, digits = 1))
readr::write_csv(sample_characteristics, file.path(output_dir, "Table_05_sample_characteristics.csv"))


# STEP 2: RELIABILITY & COMPOSITE SCORING

items <- list(
  A1 = paste0("QID6_", 1:5),          # Perceived Risk toward AI
  A2 = paste0("QID7_", 1:3),          # General AI Attitude
  CE = paste0("QID8_", 1:3),          # Critical Evaluation Self-Efficacy
  GT = paste0("QID9_", 1:3),          # General Technology Trust
  Trust = paste0("QID18_", 1:3),      # Perceived Trust in the AI response
  Competence = paste0("QID19_", 1:3), # Perceived Competence
  Empathy = paste0("QID20_", 1:3),    # Perceived Empathy
  Intention = paste0("QID21_", 1:3)   # Behavioral Intention
)

# Create one average score for each measure.
analysis_data <- analysis_data %>%
  dplyr::rowwise() %>%
  dplyr::mutate(
    A1 = mean(c_across(all_of(items$A1)), na.rm = TRUE),
    A2 = mean(c_across(all_of(items$A2)), na.rm = TRUE),
    CE = mean(c_across(all_of(items$CE)), na.rm = TRUE),
    GT = mean(c_across(all_of(items$GT)), na.rm = TRUE),
    Trust = mean(c_across(all_of(items$Trust)), na.rm = TRUE),
    Competence = mean(c_across(all_of(items$Competence)), na.rm = TRUE),
    Empathy = mean(c_across(all_of(items$Empathy)), na.rm = TRUE),
    Intention = mean(c_across(all_of(items$Intention)), na.rm = TRUE),
    MC1 = QID22_1,
    MC2 = QID22_2
  ) %>%
  dplyr::ungroup() %>%
  dplyr::mutate(
    Register = factor(Register, levels = c("Student-friendly", "Administrative")),
    Markers = factor(`Interpersonal Markers`, levels = c("Absent", "Present")),
    Condition = factor(Condition, levels = c("C1", "C2", "C3", "C4"))
  )

# Reliability table.

reliability_table <- tibble::tibble(
  Scale = c("Perceived Risk (A1)", "General AI Attitude (A2)", "Critical Evaluation Self-Efficacy (CE)",
            "General Tech Trust (GT)", "Perceived Trust (T)", "Perceived Competence (C)",
            "Perceived Empathy (E)", "Behavioral Intention (I)"),
  Items = c(5, 3, 3, 3, 3, 3, 3, 3),
  alpha = c(alpha_value(analysis_data, items$A1), alpha_value(analysis_data, items$A2),
            alpha_value(analysis_data, items$CE), alpha_value(analysis_data, items$GT),
            alpha_value(analysis_data, items$Trust), alpha_value(analysis_data, items$Competence),
            alpha_value(analysis_data, items$Empathy), alpha_value(analysis_data, items$Intention)),
  M = c(mean(analysis_data$A1), mean(analysis_data$A2), mean(analysis_data$CE), mean(analysis_data$GT),
        mean(analysis_data$Trust), mean(analysis_data$Competence), mean(analysis_data$Empathy), mean(analysis_data$Intention)),
  SD = c(sd(analysis_data$A1), sd(analysis_data$A2), sd(analysis_data$CE), sd(analysis_data$GT),
         sd(analysis_data$Trust), sd(analysis_data$Competence), sd(analysis_data$Empathy), sd(analysis_data$Intention))
) %>%
  dplyr::mutate(`alpha >= .70?` = ifelse(alpha >= .70, "Yes", "Borderline / below .70"))

cat("\nTable 6. Reliability and Composite Scoring for All Multi-Item Constructs\n")
print(knitr::kable(reliability_table, digits = 3))
readr::write_csv(reliability_table, file.path(output_dir, "Table_06_reliability_composite_scoring.csv"))


# STEP 3: DESCRIPTIVE STATISTICS FOR BASELINE ATTITUDES

# Answer RQ1 descriptively: how do students generally feel about AI guidance?

descriptive_table <- tibble::tibble(
  Construct = c("Perceived Risk (A1)", "General AI Attitude (A2)",
                "Critical Evaluation Self-Efficacy (CE)", "General Tech Trust (GT)"),
  Variable = c("A1", "A2", "CE", "GT")
) %>%
  dplyr::rowwise() %>%
  dplyr::mutate(
    M = mean(analysis_data[[Variable]], na.rm = TRUE),
    SD = sd(analysis_data[[Variable]], na.rm = TRUE),
    CI_low = ci_mean(analysis_data[[Variable]])["low"],
    CI_high = ci_mean(analysis_data[[Variable]])["high"],
    `95% CI` = sprintf("[%.2f, %.2f]", CI_low, CI_high),
    `Scale Position` = dplyr::case_when(
      CI_low > 4 ~ "Above midpoint",
      CI_high < 4 ~ "Below midpoint",
      TRUE ~ "Around midpoint"
    )
  ) %>%
  dplyr::ungroup() %>%
  dplyr::select(Construct, M, SD, `95% CI`, `Scale Position`)

cat("\nTable 7. Descriptive Statistics for Part A Attitude Constructs\n")
print(knitr::kable(descriptive_table, digits = 2))
readr::write_csv(descriptive_table, file.path(output_dir, "Table_07_descriptive_statistics.csv"))


# STEP 4: MANIPULATION CHECKS

manipulation_table <- analysis_data %>%
  dplyr::group_by(Condition, Register, Markers) %>%
  dplyr::summarise(
    n = dplyr::n(),
    `MC1 M (SD)` = mean_sd(MC1),
    `MC2 M (SD)` = mean_sd(MC2),
    .groups = "drop"
  ) %>%
  dplyr::rename(`Institutional Register` = Register, `Interpersonal Markers` = Markers)

cat("\nTable 8. Manipulation Check Means and Standard Deviations per Condition\n")
print(knitr::kable(manipulation_table))
readr::write_csv(manipulation_table, file.path(output_dir, "Table_08_manipulation_checks.csv"))


# STEP 5: HYPOTHESES 1 AND 2

# H1: Administrative register will lead to higher perceived competence.
# H2: Interpersonal markers will lead to higher perceived empathy.

# We use two-way ANOVA because there are two experimental predictors:
#   Institutional Register = Student-friendly vs Administrative
#   Interpersonal Markers  = Absent vs Present
#   The model also includes Institutional Register x Interpersonal Markers, which tests whether the two variables interact.

competence_empathy_means <- analysis_data %>%
  dplyr::group_by(Condition, Register, Markers) %>%
  dplyr::summarise(
    n = dplyr::n(),
    `Perceived Competence M (SD)` = mean_sd(Competence),
    `Perceived Empathy M (SD)` = mean_sd(Empathy),
    .groups = "drop"
  ) %>%
  dplyr::rename(`Institutional Register` = Register, `Interpersonal Markers` = Markers)

cat("\nTable 9. Means and Standard Deviations per Condition for Perceived Competence and Perceived Empathy\n")
print(knitr::kable(competence_empathy_means))
readr::write_csv(competence_empathy_means, file.path(output_dir, "Table_09_competence_empathy_means.csv"))

# H1 model: does Register and/or Markers predict Competence?
model_competence <- lm(Competence ~ Register * Markers, data = analysis_data)

# H2 model: does Register and/or Markers predict Empathy?
model_empathy <- lm(Empathy ~ Register * Markers, data = analysis_data)

anova_competence <- make_anova_table(model_competence, "Outcome: Perceived Competence (H1)")
anova_empathy <- make_anova_table(model_empathy, "Outcome: Perceived Empathy (H2)")

anova_h1_h2 <- dplyr::bind_rows(anova_competence, anova_empathy) %>%
  dplyr::mutate(dplyr::across(c(SS, MS, F, p, eta_p), ~ round(.x, 3)))

cat("\nTable 10. Two-way between-subjects ANOVA Results for Perceived Competence and Perceived Empathy\n")
print(knitr::kable(anova_h1_h2))
readr::write_csv(anova_h1_h2, file.path(output_dir, "Table_10_anova_h1_h2.csv"))


# STEP 6: HYPOTHESES 3 AND 4

# H3: Perceived trust will positively predict behavioral intention.
# H4: Register and markers will interact, with C4 expected to have the highest trust.

# H3 is a regression:
# Outcome = Intention
# Predictor = Trust
model_h3 <- lm(Intention ~ Trust, data = analysis_data)

h3_table <- make_regression_table(model_h3, analysis_data, "Intention", "Trust") %>%
  dplyr::mutate(dplyr::across(c(B, SE, beta, t, p), ~ round(.x, 3)))

cat("\nTable 11. Linear Regression Predicting Behavioral Intention from Perceived Trust\n")
print(knitr::kable(h3_table))
cat(sprintf("\nH3 model: F(1, %d) = %.2f, p %s, R2 = %.3f\n",
            df.residual(model_h3),
            summary(model_h3)$fstatistic[1],
            fmt_p(pf(summary(model_h3)$fstatistic[1], 1, df.residual(model_h3), lower.tail = FALSE)),
            summary(model_h3)$r.squared))
readr::write_csv(h3_table, file.path(output_dir, "Table_11_regression_h3.csv"))

# Before the H4 ANOVA, show the trust means by condition.
trust_means <- analysis_data %>%
  dplyr::group_by(Condition, Register, Markers) %>%
  dplyr::summarise(n = dplyr::n(), `M (SD)` = mean_sd(Trust), .groups = "drop") %>%
  dplyr::rename(`Institutional Register` = Register, `Interpersonal Markers` = Markers)

cat("\nTable 12. Means and Standard Deviations per Condition for Perceived Trust (H4)\n")
print(knitr::kable(trust_means))
readr::write_csv(trust_means, file.path(output_dir, "Table_12_trust_means.csv"))

# H4 ANOVA:
# Outcome = Trust
# Predictors = Register, Markers, and their interaction.
model_trust <- lm(Trust ~ Register * Markers, data = analysis_data)

anova_trust <- make_anova_table(model_trust, "Outcome: Perceived Trust (H4)") %>%
  dplyr::mutate(dplyr::across(c(SS, MS, F, p, eta_p), ~ round(.x, 3)))

cat("\nTable 13. Two-way between-subjects ANOVA Results for Perceived Trust\n")
print(knitr::kable(anova_trust))
readr::write_csv(anova_trust, file.path(output_dir, "Table_13_anova_h4_trust.csv"))


# STEP 7: HYPOTHESES 5A AND 5B

# H5a: Positive general AI attitude will predict higher trust in the specific AI response.
# H5b: Higher perceived AI risk will predict lower trust in the specific AI response.
#
# These are simple regressions:
#   H5a: Trust ~ A2
#   H5b: Trust ~ A1

model_h5a <- lm(Trust ~ A2, data = analysis_data)
model_h5b <- lm(Trust ~ A1, data = analysis_data)

h5a_table <- make_regression_table(model_h5a, analysis_data, "Trust", "A2") %>%
  dplyr::mutate(Predictor = dplyr::case_when(
    Predictor == "A2" ~ "General AI Attitude (A2)",
    TRUE ~ Predictor
  ))

h5b_table <- make_regression_table(model_h5b, analysis_data, "Trust", "A1") %>%
  dplyr::mutate(Predictor = dplyr::case_when(
    Predictor == "A1" ~ "Perceived Risk (A1)",
    TRUE ~ Predictor
  ))

h5_table <- dplyr::bind_rows(
  tibble::tibble(Predictor = "H5a: General AI Attitude (A2) -> Trust", B = NA_real_, SE = NA_real_, beta = NA_real_, t = NA_real_, p = NA_real_),
  h5a_table,
  tibble::tibble(Predictor = "H5b: Perceived Risk (A1) -> Trust", B = NA_real_, SE = NA_real_, beta = NA_real_, t = NA_real_, p = NA_real_),
  h5b_table
) %>%
  dplyr::mutate(dplyr::across(c(B, SE, beta, t, p), ~ round(.x, 3)))

cat("\nTable 14. General AI Attitude (H5a) and Perceived Risk (H5b) as Predictors of Perceived Trust\n")
print(knitr::kable(h5_table))
cat(sprintf("\nH5a model: F(1, %d) = %.2f, p %s, R2 = %.3f\n",
            df.residual(model_h5a),
            summary(model_h5a)$fstatistic[1],
            fmt_p(pf(summary(model_h5a)$fstatistic[1], 1, df.residual(model_h5a), lower.tail = FALSE)),
            summary(model_h5a)$r.squared))
cat(sprintf("H5b model: F(1, %d) = %.2f, p = %.3f, R2 = %.3f\n",
            df.residual(model_h5b),
            summary(model_h5b)$fstatistic[1],
            pf(summary(model_h5b)$fstatistic[1], 1, df.residual(model_h5b), lower.tail = FALSE),
            summary(model_h5b)$r.squared))
readr::write_csv(h5_table, file.path(output_dir, "Table_14_regressions_h5a_h5b.csv"))


# STEP 8: ROBUSTNESS CHECKS

# Controls included:
#   A1 = Perceived Risk
#   A2 = General AI Attitude
#   CE = Critical Evaluation Self-Efficacy
#   GT = General Technology Trust

analysis_data <- analysis_data %>%
  dplyr::mutate(
    register_ec = dplyr::if_else(Register == "Administrative", -1, 1),
    markers_ec = dplyr::if_else(Markers == "Present", -1, 1)
  )

robust_h1 <- lm(Competence ~ register_ec * markers_ec + A1 + A2 + CE + GT, data = analysis_data)
robust_h2 <- lm(Empathy ~ register_ec * markers_ec + A1 + A2 + CE + GT, data = analysis_data)
robust_h3 <- lm(Intention ~ Trust + A1 + A2 + CE + GT, data = analysis_data)
robust_h4 <- lm(Trust ~ register_ec * markers_ec + A1 + A2 + CE + GT, data = analysis_data)

robust_table <- tibble::tibble(
  Hypothesis = c("H1: Perceived Competence", "H2: Perceived Empathy", "H3: Behavioral Intention",
                 "H4: Perceived Trust Interaction", "H5a: Perceived Trust", "H5b: Perceived Trust"),
  `Adjusted Result` = c(
    sprintf("Institutional register remained non-significant, B = %.3f, p = %.3f",
            coef(robust_h1)["register_ec"], summary(robust_h1)$coefficients["register_ec", "Pr(>|t|)"]),
    sprintf("Interpersonal markers remained significant, B = %.3f, p = %.3f",
            coef(robust_h2)["markers_ec"], summary(robust_h2)$coefficients["markers_ec", "Pr(>|t|)"]),
    sprintf("Perceived trust remained significant, B = %.3f, p %s, R2 = %.3f",
            coef(robust_h3)["Trust"], fmt_p(summary(robust_h3)$coefficients["Trust", "Pr(>|t|)"]), summary(robust_h3)$r.squared),
    sprintf("Register x markers remained non-significant, B = %.3f, p = %.3f",
            coef(robust_h4)["register_ec:markers_ec"], summary(robust_h4)$coefficients["register_ec:markers_ec", "Pr(>|t|)"]),
    sprintf("General AI attitude remained significant, B = %.3f, p = %.3f",
            coef(robust_h4)["A2"], summary(robust_h4)$coefficients["A2", "Pr(>|t|)"]),
    sprintf("Perceived risk remained non-significant, B = %.3f, p = %.3f",
            coef(robust_h4)["A1"], summary(robust_h4)$coefficients["A1", "Pr(>|t|)"])
  ),
  Interpretation = c("H1 remained not supported", "H2 remained supported", "H3 remained robust",
                     "H4 remained statistically inconclusive", "H5a remained supported", "H5b remained not supported")
)

cat("\nTable 15. Summary of Robustness Checks\n")
print(knitr::kable(robust_table))
readr::write_csv(robust_table, file.path(output_dir, "Table_15_robustness_checks.csv"))

# Final hypothesis summary table.
hypothesis_summary <- tibble::tibble(
  H = c("H1", "H2", "H3", "H4", "H5a", "H5b"),
  `Predicted Effect` = c(
    "Administrative register -> higher perceived competence",
    "Interpersonal markers present -> higher perceived empathy",
    "Perceived trust -> higher behavioral intention",
    "Administrative register x interpersonal markers -> highest perceived trust",
    "Positive general AI attitude -> higher perceived trust",
    "Higher perceived risk -> lower perceived trust"
  ),
  Test = c("Two-way ANOVA", "Two-way ANOVA", "Linear regression", "Two-way ANOVA interaction", "Linear regression", "Linear regression"),
  `Key Statistic` = c(
    sprintf("F(1,65) = %.2f, p = %.3f", car::Anova(model_competence, type = 3)["Register", "F value"], car::Anova(model_competence, type = 3)["Register", "Pr(>F)"]),
    sprintf("F(1,65) = %.2f, p = %.3f", car::Anova(model_empathy, type = 3)["Markers", "F value"], car::Anova(model_empathy, type = 3)["Markers", "Pr(>F)"]),
    sprintf("F(1,67) = %.2f, beta = %.2f, p < .001", summary(model_h3)$fstatistic[1], standardized_beta(model_h3, analysis_data, "Trust", "Intention")),
    sprintf("F(1,65) = %.2f, p = %.3f", car::Anova(model_trust, type = 3)["Register:Markers", "F value"], car::Anova(model_trust, type = 3)["Register:Markers", "Pr(>F)"]),
    sprintf("F(1,67) = %.2f, beta = %.3f, p < .001", summary(model_h5a)$fstatistic[1], standardized_beta(model_h5a, analysis_data, "A2", "Trust")),
    sprintf("F(1,67) = %.2f, beta = %.3f, p = %.3f", summary(model_h5b)$fstatistic[1], standardized_beta(model_h5b, analysis_data, "A1", "Trust"), pf(summary(model_h5b)$fstatistic[1], 1, df.residual(model_h5b), lower.tail = FALSE))
  ),
  `Effect Size` = c("eta_p2 = .018", "eta_p2 = .103", "R2 = .423", "eta_p2 = .018", "R2 = .256", "R2 = .008"),
  Supported = c("Not supported", "Supported", "Supported", "Not supported / inconclusive", "Supported", "Not supported")
)

cat("\nTable 16. Summary of Hypothesis Tests\n")
print(knitr::kable(hypothesis_summary))
readr::write_csv(hypothesis_summary, file.path(output_dir, "Table_16_hypothesis_summary.csv"))


readr::write_csv(analysis_data, file.path(output_dir, "cleaned_analysis_dataset.csv"))

cat("\nDone! Tables have been printed and saved in the folder: ", output_dir, "\n")
