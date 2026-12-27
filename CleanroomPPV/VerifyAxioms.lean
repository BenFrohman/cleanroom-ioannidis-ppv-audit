import CleanroomPPV.Models
import CleanroomPPV.Boundaries
import CleanroomPPV.Table4Cert
import CleanroomPPV.Semantics

-- Models (10 theorems)
#print axioms CleanroomPPV.ppvBase_denom_pos
#print axioms CleanroomPPV.ppvBias_denom_pos
#print axioms CleanroomPPV.ppvTeams_denom_pos
#print axioms CleanroomPPV.ppvBF_denom_pos
#print axioms CleanroomPPV.ppvBias_zero
#print axioms CleanroomPPV.ppvBias_one
#print axioms CleanroomPPV.ppvTeams_one
#print axioms CleanroomPPV.ppvBase_eq_ppvBF
#print axioms CleanroomPPV.ppvBias_eq_ppvBF
#print axioms CleanroomPPV.ppvTeams_eq_ppvBF

-- Boundaries (22 theorems)
#print axioms CleanroomPPV.ppvBase_mem_Icc
#print axioms CleanroomPPV.ppvBase_mem_Ioo
#print axioms CleanroomPPV.ppvBias_mem_Icc
#print axioms CleanroomPPV.ppvTeams_mem_Icc
#print axioms CleanroomPPV.ppvBF_mem_Ioo
#print axioms CleanroomPPV.ppvBase_lt_half_iff
#print axioms CleanroomPPV.ppvBase_gt_half_iff
#print axioms CleanroomPPV.ppvBias_lt_half_iff
#print axioms CleanroomPPV.ppvBias_gt_half_iff
#print axioms CleanroomPPV.ppvTeams_lt_half_iff
#print axioms CleanroomPPV.ppvTeams_gt_half_iff
#print axioms CleanroomPPV.ppvBF_gt_half_iff
#print axioms CleanroomPPV.ppvBF_lt_half_iff
#print axioms CleanroomPPV.ppvBase_strictMono_R
#print axioms CleanroomPPV.ppvBase_strictAnti_beta
#print axioms CleanroomPPV.ppvBase_strictAnti_alpha
#print axioms CleanroomPPV.ppvBF_strictMono_bf
#print axioms CleanroomPPV.ppvBias_strictAnti_u
#print axioms CleanroomPPV.ppvBias_le_ppvBase
#print axioms CleanroomPPV.ppvTeams_lt_ppvBase_iff
#print axioms CleanroomPPV.goodman_greenland_flip
#print axioms CleanroomPPV.goodman_greenland_bias_cap

-- Table4Cert (10 theorems)
#print axioms CleanroomPPV.table4_row1_exact
#print axioms CleanroomPPV.table4_row2_exact
#print axioms CleanroomPPV.table4_row3_exact
#print axioms CleanroomPPV.table4_row4_exact
#print axioms CleanroomPPV.table4_row5_exact
#print axioms CleanroomPPV.table4_row6_exact
#print axioms CleanroomPPV.table4_row7_exact
#print axioms CleanroomPPV.table4_row8_exact
#print axioms CleanroomPPV.table4_row9_exact
#print axioms CleanroomPPV.table4_majority_classification

-- Semantics (3 theorems)
#print axioms CleanroomPPV.formal_claim_proved
#print axioms CleanroomPPV.intended_correspondence
#print axioms CleanroomPPV.paper_claim_proved
