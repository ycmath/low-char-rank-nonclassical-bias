/-
  Exhaustive kernel axiom inventory for LowCharRank (Lean v4.35.0).
  Covers 100% of public theorems and public source definitions/structures/
  constructors across all 9 LowCharRank submodules, followed by a fail-closed
  environment-wide Lean.collectAxioms sweep over ALL LowCharRank.* constants
  (including private and compiler-auxiliary declarations) with dynamic public
  counting and exact set-equality cross-checking against the listed inventory,
  verifying that every constant lies strictly within [propext, Quot.sound].
-/
import Lean
import LowCharRank

-- LowCharRank.FinFieldCore (180 theorems, 86 defs/types)
#print axioms LowCharRank.F16
#print axioms LowCharRank.F2
#print axioms LowCharRank.F3
#print axioms LowCharRank.F4
#print axioms LowCharRank.FMat
#print axioms LowCharRank.FVec
#print axioms LowCharRank.FinField
#print axioms LowCharRank.FinField.add
#print axioms LowCharRank.FinField.add_assoc
#print axioms LowCharRank.FinField.add_comm
#print axioms LowCharRank.FinField.add_left_cancel
#print axioms LowCharRank.FinField.add_left_comm
#print axioms LowCharRank.FinField.add_mul
#print axioms LowCharRank.FinField.add_neg_self
#print axioms LowCharRank.FinField.add_right_cancel
#print axioms LowCharRank.FinField.add_sub_cancel
#print axioms LowCharRank.FinField.add_zero
#print axioms LowCharRank.FinField.decEq
#print axioms LowCharRank.FinField.elems
#print axioms LowCharRank.FinField.elems_indexOf
#print axioms LowCharRank.FinField.eq_neg_of_add_eq_zero
#print axioms LowCharRank.FinField.indexOf
#print axioms LowCharRank.FinField.indexOf_elems
#print axioms LowCharRank.FinField.inv
#print axioms LowCharRank.FinField.inv_mul_cancel
#print axioms LowCharRank.FinField.inv_zero
#print axioms LowCharRank.FinField.isZero
#print axioms LowCharRank.FinField.mk
#print axioms LowCharRank.FinField.mul
#print axioms LowCharRank.FinField.mul_add
#print axioms LowCharRank.FinField.mul_assoc
#print axioms LowCharRank.FinField.mul_comm
#print axioms LowCharRank.FinField.mul_eq_zero_iff
#print axioms LowCharRank.FinField.mul_inv_cancel
#print axioms LowCharRank.FinField.mul_left_comm
#print axioms LowCharRank.FinField.mul_neg
#print axioms LowCharRank.FinField.mul_one
#print axioms LowCharRank.FinField.mul_sub
#print axioms LowCharRank.FinField.mul_zero
#print axioms LowCharRank.FinField.neg
#print axioms LowCharRank.FinField.neg_add
#print axioms LowCharRank.FinField.neg_add_self
#print axioms LowCharRank.FinField.neg_mul
#print axioms LowCharRank.FinField.neg_neg
#print axioms LowCharRank.FinField.neg_zero
#print axioms LowCharRank.FinField.one
#print axioms LowCharRank.FinField.one_mul
#print axioms LowCharRank.FinField.one_ne_zero
#print axioms LowCharRank.FinField.q
#print axioms LowCharRank.FinField.q_ge_two
#print axioms LowCharRank.FinField.q_pos
#print axioms LowCharRank.FinField.sub
#print axioms LowCharRank.FinField.sub_add_cancel
#print axioms LowCharRank.FinField.sub_eq_zero_iff
#print axioms LowCharRank.FinField.sub_mul
#print axioms LowCharRank.FinField.sub_self
#print axioms LowCharRank.FinField.sub_zero
#print axioms LowCharRank.FinField.zero
#print axioms LowCharRank.FinField.zero_add
#print axioms LowCharRank.FinField.zero_mul
#print axioms LowCharRank.KernelCert
#print axioms LowCharRank.KernelCert.basis
#print axioms LowCharRank.KernelCert.basis_free_diag
#print axioms LowCharRank.KernelCert.basis_support_pivot
#print axioms LowCharRank.KernelCert.coord
#print axioms LowCharRank.KernelCert.coord_def
#print axioms LowCharRank.KernelCert.coord_left_inverse
#print axioms LowCharRank.KernelCert.free
#print axioms LowCharRank.KernelCert.freeCols
#print axioms LowCharRank.KernelCert.freeCols_inj
#print axioms LowCharRank.KernelCert.freeCols_not_pivot
#print axioms LowCharRank.KernelCert.isPivot
#print axioms LowCharRank.KernelCert.kernel_complete
#print axioms LowCharRank.KernelCert.kernel_sound
#print axioms LowCharRank.KernelCert.mk
#print axioms LowCharRank.KernelCert.pivot_count
#print axioms LowCharRank.KernelCert.rank
#print axioms LowCharRank.KernelCert.rank_le_rows
#print axioms LowCharRank.KernelCert.size_eq
#print axioms LowCharRank.amgm_nat
#print axioms LowCharRank.amgm_nat_strict
#print axioms LowCharRank.beqFin
#print axioms LowCharRank.beqFin_comm
#print axioms LowCharRank.beqFin_false_iff
#print axioms LowCharRank.beqFin_self
#print axioms LowCharRank.beqFin_true_iff
#print axioms LowCharRank.beqVec
#print axioms LowCharRank.beqVec_true_iff
#print axioms LowCharRank.countFin
#print axioms LowCharRank.countFin_clear_true
#print axioms LowCharRank.countFin_congr
#print axioms LowCharRank.countFin_disjoint_add
#print axioms LowCharRank.countFin_false
#print axioms LowCharRank.countFin_ge_of_inj
#print axioms LowCharRank.countFin_le_n
#print axioms LowCharRank.countFin_set_true
#print axioms LowCharRank.countFin_true
#print axioms LowCharRank.countNe
#print axioms LowCharRank.countNe_append
#print axioms LowCharRank.countVec
#print axioms LowCharRank.countVec_kernel_eq_pow
#print axioms LowCharRank.deltaF
#print axioms LowCharRank.deltaF_comm
#print axioms LowCharRank.dotF
#print axioms LowCharRank.extendKernelCert
#print axioms LowCharRank.f16Add
#print axioms LowCharRank.f16Add_assoc
#print axioms LowCharRank.f16Add_comm
#print axioms LowCharRank.f16Add_self
#print axioms LowCharRank.f16Fst
#print axioms LowCharRank.f16Inv
#print axioms LowCharRank.f16Mul
#print axioms LowCharRank.f16Mul_add
#print axioms LowCharRank.f16Mul_assoc
#print axioms LowCharRank.f16Mul_comm
#print axioms LowCharRank.f16Mul_inv_cancel
#print axioms LowCharRank.f16OfF4
#print axioms LowCharRank.f16OfF4_fst
#print axioms LowCharRank.f16OfF4_snd
#print axioms LowCharRank.f16One_mul
#print axioms LowCharRank.f16Snd
#print axioms LowCharRank.f16Zero_add
#print axioms LowCharRank.f16_eta
#print axioms LowCharRank.f16_ext
#print axioms LowCharRank.f2ToF16
#print axioms LowCharRank.f3Add
#print axioms LowCharRank.f3Inv
#print axioms LowCharRank.f3Mul
#print axioms LowCharRank.f3Neg
#print axioms LowCharRank.f4Add
#print axioms LowCharRank.f4Add_assoc
#print axioms LowCharRank.f4Add_comm
#print axioms LowCharRank.f4Add_mul
#print axioms LowCharRank.f4Add_self
#print axioms LowCharRank.f4Add_zero_left
#print axioms LowCharRank.f4Inv
#print axioms LowCharRank.f4Mul
#print axioms LowCharRank.f4Mul_add
#print axioms LowCharRank.f4Mul_assoc
#print axioms LowCharRank.f4Mul_comm
#print axioms LowCharRank.f4Mul_one_left
#print axioms LowCharRank.f4Mul_zero_left
#print axioms LowCharRank.finToList
#print axioms LowCharRank.finToList_length
#print axioms LowCharRank.finToList_prod
#print axioms LowCharRank.finToList_sum
#print axioms LowCharRank.findFin
#print axioms LowCharRank.findFin_none
#print axioms LowCharRank.findFin_some
#print axioms LowCharRank.initVec
#print axioms LowCharRank.instDecEqFVec
#print axioms LowCharRank.instDecEqOfFinField
#print axioms LowCharRank.instFinFieldF16
#print axioms LowCharRank.instFinFieldF2
#print axioms LowCharRank.instFinFieldF3
#print axioms LowCharRank.instFinFieldF4
#print axioms LowCharRank.isZeroVec
#print axioms LowCharRank.isZeroVec_false_iff
#print axioms LowCharRank.isZeroVec_true_iff
#print axioms LowCharRank.kernelCertZero
#print axioms LowCharRank.listProd
#print axioms LowCharRank.listProd_append
#print axioms LowCharRank.listProd_eq_pow_of_countNe_zero
#print axioms LowCharRank.listProd_replicate
#print axioms LowCharRank.listSum
#print axioms LowCharRank.listSum_append
#print axioms LowCharRank.listSum_eq_mul_of_all_le
#print axioms LowCharRank.listSum_ge_mul_of_all_ge
#print axioms LowCharRank.listSum_gt_mul_of_all_ge_exists_gt
#print axioms LowCharRank.listSum_lt_mul_of_all_le_exists_lt
#print axioms LowCharRank.listSum_replicate
#print axioms LowCharRank.list_amgm
#print axioms LowCharRank.list_amgm_aux
#print axioms LowCharRank.list_amgm_strict
#print axioms LowCharRank.matAdd
#print axioms LowCharRank.matId
#print axioms LowCharRank.matMul
#print axioms LowCharRank.matMul_assoc
#print axioms LowCharRank.matMul_id_left
#print axioms LowCharRank.matMul_id_right
#print axioms LowCharRank.matMul_vec
#print axioms LowCharRank.matNullity
#print axioms LowCharRank.matRank
#print axioms LowCharRank.matRank_eq_zero_iff
#print axioms LowCharRank.matRank_id
#print axioms LowCharRank.matRank_le_cols
#print axioms LowCharRank.matRank_le_rows
#print axioms LowCharRank.matRank_mul_le_left
#print axioms LowCharRank.matRank_mul_le_right
#print axioms LowCharRank.matRank_trans
#print axioms LowCharRank.matRank_trans_le
#print axioms LowCharRank.matRank_zero
#print axioms LowCharRank.matScale
#print axioms LowCharRank.matTrans
#print axioms LowCharRank.matVecMul
#print axioms LowCharRank.matVecMul_add
#print axioms LowCharRank.matVecMul_id
#print axioms LowCharRank.matVecMul_matAdd
#print axioms LowCharRank.matVecMul_scale
#print axioms LowCharRank.matVecMul_zero
#print axioms LowCharRank.matVecMul_zeroMat
#print axioms LowCharRank.matZero
#print axioms LowCharRank.mem_finToList_iff
#print axioms LowCharRank.mem_repList_iff
#print axioms LowCharRank.nat_le_of_pow_le
#print axioms LowCharRank.nat_lt_of_pow_lt
#print axioms LowCharRank.prodFin
#print axioms LowCharRank.prodFin_congr
#print axioms LowCharRank.prodFin_le
#print axioms LowCharRank.prodFin_mul_left
#print axioms LowCharRank.prodFin_pow_base
#print axioms LowCharRank.rank_le_of_kernel_sub
#print axioms LowCharRank.rank_nullity_rect
#print axioms LowCharRank.repList
#print axioms LowCharRank.repList_length
#print axioms LowCharRank.repList_prod
#print axioms LowCharRank.repList_sum
#print axioms LowCharRank.rrefKernelCert
#print axioms LowCharRank.skipFin
#print axioms LowCharRank.skipFin_inj
#print axioms LowCharRank.skipFin_ne
#print axioms LowCharRank.snocVec
#print axioms LowCharRank.snocVec_add
#print axioms LowCharRank.snocVec_init_last
#print axioms LowCharRank.sumF
#print axioms LowCharRank.sumF_add
#print axioms LowCharRank.sumF_congr
#print axioms LowCharRank.sumF_delta_left
#print axioms LowCharRank.sumF_delta_right
#print axioms LowCharRank.sumF_mul_left
#print axioms LowCharRank.sumF_mul_right
#print axioms LowCharRank.sumF_neg
#print axioms LowCharRank.sumF_skip
#print axioms LowCharRank.sumF_sub
#print axioms LowCharRank.sumF_swap
#print axioms LowCharRank.sumF_zero
#print axioms LowCharRank.sumFin
#print axioms LowCharRank.sumFin_add
#print axioms LowCharRank.sumFin_bij
#print axioms LowCharRank.sumFin_congr
#print axioms LowCharRank.sumFin_const
#print axioms LowCharRank.sumFin_le
#print axioms LowCharRank.sumFin_mul_left
#print axioms LowCharRank.sumVec
#print axioms LowCharRank.sumVec_add
#print axioms LowCharRank.sumVec_congr
#print axioms LowCharRank.sumVec_const
#print axioms LowCharRank.sumVec_delta
#print axioms LowCharRank.sumVec_kernel_eq
#print axioms LowCharRank.sumVec_le
#print axioms LowCharRank.sumVec_mul_left
#print axioms LowCharRank.sumVec_shift_inv
#print axioms LowCharRank.sumVec_swap
#print axioms LowCharRank.unitVec
#print axioms LowCharRank.vecAdd
#print axioms LowCharRank.vecAdd_assoc
#print axioms LowCharRank.vecAdd_comm
#print axioms LowCharRank.vecAdd_neg_self
#print axioms LowCharRank.vecAdd_zero_left
#print axioms LowCharRank.vecAdd_zero_right
#print axioms LowCharRank.vecNeg
#print axioms LowCharRank.vecScale
#print axioms LowCharRank.vecSub
#print axioms LowCharRank.vecZero
#print axioms LowCharRank.weighted_amgm_nat
#print axioms LowCharRank.weighted_amgm_nat_strict

-- LowCharRank.MatrixCoverAvg (36 theorems, 20 defs/types)
#print axioms LowCharRank.CoverData
#print axioms LowCharRank.CoverData.U
#print axioms LowCharRank.CoverData.V
#print axioms LowCharRank.CoverData.c1
#print axioms LowCharRank.CoverData.c2
#print axioms LowCharRank.CoverData.mk
#print axioms LowCharRank.CoverDataValid
#print axioms LowCharRank.HasMatrixCover
#print axioms LowCharRank.appendVec_fst_snd
#print axioms LowCharRank.appendVec_snoc
#print axioms LowCharRank.buildCoverDataAux
#print axioms LowCharRank.buildCoverDataAux_spec
#print axioms LowCharRank.buildMatrixCover
#print axioms LowCharRank.buildMatrixCover_spec
#print axioms LowCharRank.colOverlap
#print axioms LowCharRank.concatVec
#print axioms LowCharRank.dotF_matVecMul_trans
#print axioms LowCharRank.findVec
#print axioms LowCharRank.findVec_none
#print axioms LowCharRank.findVec_some
#print axioms LowCharRank.fstVec
#print axioms LowCharRank.fstVec_appendVec
#print axioms LowCharRank.hconcat
#print axioms LowCharRank.matAdd_zero_r
#print axioms LowCharRank.matMul_add_left
#print axioms LowCharRank.matMul_add_right
#print axioms LowCharRank.matMul_hconcat_vconcat
#print axioms LowCharRank.matMul_zero_l
#print axioms LowCharRank.matRank_add_le
#print axioms LowCharRank.matRank_hconcat_le
#print axioms LowCharRank.matRank_left_kernelBasis_mul
#print axioms LowCharRank.matRank_mul_kernelBasis
#print axioms LowCharRank.matRank_vconcat_add_eq
#print axioms LowCharRank.matRank_vconcat_add_hconcat_le
#print axioms LowCharRank.matRank_vconcat_le
#print axioms LowCharRank.matTrans_hconcat
#print axioms LowCharRank.matTrans_mul
#print axioms LowCharRank.matTrans_vconcat
#print axioms LowCharRank.matVecMul_hconcat_append
#print axioms LowCharRank.matVecMul_vconcat_eq_zero_iff
#print axioms LowCharRank.matrix_space_cover_avg
#print axioms LowCharRank.pivRowsList
#print axioms LowCharRank.pivRowsList_length
#print axioms LowCharRank.pivRowsMat
#print axioms LowCharRank.pivRowsMat_ker_bwd
#print axioms LowCharRank.pivRowsMat_ker_fwd
#print axioms LowCharRank.pow_inj_exp
#print axioms LowCharRank.pow_strict_mono_exp
#print axioms LowCharRank.rank_sum_overlaps
#print axioms LowCharRank.rowOverlap
#print axioms LowCharRank.sndVec
#print axioms LowCharRank.sndVec_appendVec
#print axioms LowCharRank.sumF_append
#print axioms LowCharRank.sumVec_append
#print axioms LowCharRank.sumVec_mul_right
#print axioms LowCharRank.vconcat

-- LowCharRank.SliceAnalytic3 (37 theorems, 16 defs/types)
#print axioms LowCharRank.HasQwLinLe
#print axioms LowCharRank.HasSliceRankLe
#print axioms LowCharRank.HasZeroBox
#print axioms LowCharRank.Tensor3
#print axioms LowCharRank.argminFin
#print axioms LowCharRank.argminFin_le
#print axioms LowCharRank.argminVec
#print axioms LowCharRank.argminVec_le
#print axioms LowCharRank.concatFinList
#print axioms LowCharRank.concatFinList_length
#print axioms LowCharRank.concatFinList_prod
#print axioms LowCharRank.concatFinList_sum
#print axioms LowCharRank.contract12
#print axioms LowCharRank.contract12_eq_slice2
#print axioms LowCharRank.evalT
#print axioms LowCharRank.evalT_eq_dotF_slice1
#print axioms LowCharRank.evalT_tripartite
#print axioms LowCharRank.grand_theorem_b1_constructive
#print axioms LowCharRank.grand_theorem_b1_sr_le_3ar
#print axioms LowCharRank.grand_theorem_b1_strict
#print axioms LowCharRank.mem_concatFinList_iff
#print axioms LowCharRank.mem_repVecList_iff
#print axioms LowCharRank.prodVec
#print axioms LowCharRank.prodVec_congr
#print axioms LowCharRank.prodVec_mul_left
#print axioms LowCharRank.prodVec_pow_base
#print axioms LowCharRank.prodVec_pow_split
#print axioms LowCharRank.qw_lin_le_sr
#print axioms LowCharRank.qw_lin_lt_three_ar
#print axioms LowCharRank.repVecList
#print axioms LowCharRank.repVecList_length
#print axioms LowCharRank.repVecList_prod
#print axioms LowCharRank.repVecList_sum
#print axioms LowCharRank.slice1
#print axioms LowCharRank.slice1_add
#print axioms LowCharRank.slice1_unitVec
#print axioms LowCharRank.slice1_zero
#print axioms LowCharRank.slice2
#print axioms LowCharRank.sliceBoxCost
#print axioms LowCharRank.sliceBoxCost_bound
#print axioms LowCharRank.sliceBoxCost_valid
#print axioms LowCharRank.sr_le_three_qw_lin
#print axioms LowCharRank.sr_le_tripartite_qw_lin
#print axioms LowCharRank.sumVec_ge_point
#print axioms LowCharRank.sum_rank1_over_Z
#print axioms LowCharRank.tripartiteTensor
#print axioms LowCharRank.tripartite_qw_lin_le_sr
#print axioms LowCharRank.weighted_amgm_vec
#print axioms LowCharRank.weighted_amgm_vec_strict
#print axioms LowCharRank.zeroCount
#print axioms LowCharRank.zeroCount_eq_sum_a
#print axioms LowCharRank.zeroCount_eq_sum_b
#print axioms LowCharRank.zeroCount_pos

-- LowCharRank.Sharp3x3x3 (36 theorems, 17 defs/types)
#print axioms LowCharRank.IsVanishSym
#print axioms LowCharRank.T_O710
#print axioms LowCharRank.U_O710_iso
#print axioms LowCharRank.adj3
#print axioms LowCharRank.allPow2
#print axioms LowCharRank.allPow2_sound
#print axioms LowCharRank.compare_exchange_12
#print axioms LowCharRank.compare_exchange_23
#print axioms LowCharRank.det2
#print axioms LowCharRank.det3
#print axioms LowCharRank.det3Tensor
#print axioms LowCharRank.det3Tensor_zeroCount
#print axioms LowCharRank.det3_ne_zero_imp_rank3
#print axioms LowCharRank.diag3Tensor
#print axioms LowCharRank.diag3_zeroCount
#print axioms LowCharRank.evalT_add1
#print axioms LowCharRank.evalT_add2
#print axioms LowCharRank.evalT_add3
#print axioms LowCharRank.fin2_all
#print axioms LowCharRank.fin3_all
#print axioms LowCharRank.fin7_all
#print axioms LowCharRank.isO710Triple
#print axioms LowCharRank.maskNatToVec7
#print axioms LowCharRank.maskToVec7
#print axioms LowCharRank.matRank_le_of_vanish_subspaces
#print axioms LowCharRank.matRank_scale
#print axioms LowCharRank.mem_image_of_left_kernel_zero
#print axioms LowCharRank.o710ContractZeroBool
#print axioms LowCharRank.o710NatZero
#print axioms LowCharRank.o710Third
#print axioms LowCharRank.o710_has_qw_lin_3
#print axioms LowCharRank.o710_has_rank_4_slice
#print axioms LowCharRank.o710_min_nonzero_rank_ge_4
#print axioms LowCharRank.o710_not_qw_lin_2
#print axioms LowCharRank.o710_sr_eq_7_lt_9
#print axioms LowCharRank.o710_sym
#print axioms LowCharRank.o710_zeroCount_eq_760
#print axioms LowCharRank.rankCount3
#print axioms LowCharRank.rankCount3_sum
#print axioms LowCharRank.sharp_3x3x3_all_fq_of_regimes
#print axioms LowCharRank.sharp_3x3x3_crossover_witness
#print axioms LowCharRank.sr3_imp_rankCount3_zero_eq_1
#print axioms LowCharRank.sr3_imp_slice1_inj
#print axioms LowCharRank.sr3_two_indep_rank1_comb_rank2
#print axioms LowCharRank.subspace_cap_sum_codim
#print axioms LowCharRank.sumPow2
#print axioms LowCharRank.sumPow2_congr
#print axioms LowCharRank.sumVec7_eq_sumPow2
#print axioms LowCharRank.symmetric_flag_zero_box
#print axioms LowCharRank.symmetric_sr_ge_min_tau_rho
#print axioms LowCharRank.vec7_eq_maskToVec7
#print axioms LowCharRank.zeroCount_3x3x3_eq21
#print axioms LowCharRank.zeroCount_3x3x3_eq_hist

-- LowCharRank.WeylDefectBridge (64 theorems, 12 defs/types)
#print axioms LowCharRank.F2_add_self
#print axioms LowCharRank.IsCubicWithTensor
#print axioms LowCharRank.IsQuadWithBilinear
#print axioms LowCharRank.cauchy_schwarz_vec
#print axioms LowCharRank.collisionDefectNum
#print axioms LowCharRank.collisionDefectNum_add
#print axioms LowCharRank.deriv1
#print axioms LowCharRank.dotF_add_left
#print axioms LowCharRank.dotF_add_right
#print axioms LowCharRank.dotF_append
#print axioms LowCharRank.dotF_snoc
#print axioms LowCharRank.dotF_zero_left
#print axioms LowCharRank.dotF_zero_right
#print axioms LowCharRank.flat_spectrum_sum_sq_eq
#print axioms LowCharRank.fourierL1Num
#print axioms LowCharRank.fourierL1Num_add_le
#print axioms LowCharRank.fourierL1Num_ge_pow
#print axioms LowCharRank.fourierL1Num_shift
#print axioms LowCharRank.grand_theorem_b4_ar_lower_bound
#print axioms LowCharRank.grand_theorem_b4_combined_lower_bound
#print axioms LowCharRank.grand_theorem_b4_deriv_spectral_id
#print axioms LowCharRank.grand_theorem_b4_max_rk_lower_bound
#print axioms LowCharRank.grand_theorem_b4_weyl_defect_bridge
#print axioms LowCharRank.holder_l2_l1_l4
#print axioms LowCharRank.int_natAbs_pow4
#print axioms LowCharRank.int_natAbs_sq
#print axioms LowCharRank.isQuad_deriv1
#print axioms LowCharRank.moment_sq_le_one_three
#print axioms LowCharRank.parseval_walshInt
#print axioms LowCharRank.quad_fourierL1Num_sq
#print axioms LowCharRank.quad_walsh_fourth_moment
#print axioms LowCharRank.quad_walsh_sq_dichotomy
#print axioms LowCharRank.sepBentCubic
#print axioms LowCharRank.sepBentCubic_fourierL1Num
#print axioms LowCharRank.sepBentCubic_isCubicWithTensor
#print axioms LowCharRank.sepBentCubic_walsh_exact
#print axioms LowCharRank.sepBentTensor
#print axioms LowCharRank.sepBentTensor_qw_lin_le_1
#print axioms LowCharRank.sepBentTensor_sr_le_3
#print axioms LowCharRank.sepMaskCubic
#print axioms LowCharRank.sepMaskCubic_fourierL1Num
#print axioms LowCharRank.sepMaskCubic_walsh_abs
#print axioms LowCharRank.signF2
#print axioms LowCharRank.signF2_add
#print axioms LowCharRank.signF2_natAbs
#print axioms LowCharRank.signF2_sq
#print axioms LowCharRank.sumFinInt
#print axioms LowCharRank.sumFinInt_add
#print axioms LowCharRank.sumFinInt_congr
#print axioms LowCharRank.sumFinInt_const
#print axioms LowCharRank.sumFinInt_mul_left
#print axioms LowCharRank.sumFinInt_mul_right
#print axioms LowCharRank.sumFinInt_natAbs_le
#print axioms LowCharRank.sumFinInt_ofNat
#print axioms LowCharRank.sumFinInt_swap
#print axioms LowCharRank.sumVecInt
#print axioms LowCharRank.sumVecInt_add
#print axioms LowCharRank.sumVecInt_append
#print axioms LowCharRank.sumVecInt_char_orth
#print axioms LowCharRank.sumVecInt_congr
#print axioms LowCharRank.sumVecInt_const
#print axioms LowCharRank.sumVecInt_delta
#print axioms LowCharRank.sumVecInt_hom_dichotomy
#print axioms LowCharRank.sumVecInt_kernel_eq
#print axioms LowCharRank.sumVecInt_mul_left
#print axioms LowCharRank.sumVecInt_mul_right
#print axioms LowCharRank.sumVecInt_natAbs_le
#print axioms LowCharRank.sumVecInt_ofNat
#print axioms LowCharRank.sumVecInt_shift_inv
#print axioms LowCharRank.sumVecInt_swap
#print axioms LowCharRank.sumVec_F2_succ
#print axioms LowCharRank.vecAdd_self_F2
#print axioms LowCharRank.walshInt
#print axioms LowCharRank.walshInt_convolution
#print axioms LowCharRank.walshInt_fourth_moment
#print axioms LowCharRank.walshInt_inversion

-- LowCharRank.Order4Schur (42 theorems, 34 defs/types)
#print axioms LowCharRank.HasPR4
#print axioms LowCharRank.PR4Term
#print axioms LowCharRank.PR4Term.ctorElim
#print axioms LowCharRank.PR4Term.ctorElimType
#print axioms LowCharRank.PR4Term.pair12
#print axioms LowCharRank.PR4Term.pair13
#print axioms LowCharRank.PR4Term.pair14
#print axioms LowCharRank.PR4Term.sliceW
#print axioms LowCharRank.PR4Term.sliceX
#print axioms LowCharRank.PR4Term.sliceY
#print axioms LowCharRank.PR4Term.sliceZ
#print axioms LowCharRank.Tensor4
#print axioms LowCharRank.TruncMat
#print axioms LowCharRank.TruncMat.m00
#print axioms LowCharRank.TruncMat.m01
#print axioms LowCharRank.TruncMat.m10
#print axioms LowCharRank.TruncMat.m11
#print axioms LowCharRank.TruncMat.mk
#print axioms LowCharRank.evalPR4Term
#print axioms LowCharRank.evalT4
#print axioms LowCharRank.gibbs_first_slot_exact
#print axioms LowCharRank.gibbs_matrix_rank_exact
#print axioms LowCharRank.gibbs_second_slot_exact
#print axioms LowCharRank.hasPR4_add
#print axioms LowCharRank.hasPR4_mono
#print axioms LowCharRank.hasPR4_zero
#print axioms LowCharRank.hasPR4_zero_of_full_zeroCount
#print axioms LowCharRank.kernel_interp_f16
#print axioms LowCharRank.lemma5_schur_correction_pr4
#print axioms LowCharRank.lemma6_rank_decay_f16
#print axioms LowCharRank.matAdd_zero_left
#print axioms LowCharRank.matAdd_zero_right
#print axioms LowCharRank.matMul_neg_left
#print axioms LowCharRank.matMul_neg_right
#print axioms LowCharRank.matMul_zero_left
#print axioms LowCharRank.matMul_zero_right
#print axioms LowCharRank.matNeg
#print axioms LowCharRank.matSliceT4
#print axioms LowCharRank.matSlice_eq_xSlice
#print axioms LowCharRank.matSlice_eq_ySlice
#print axioms LowCharRank.order4_f16_wf_induction
#print axioms LowCharRank.poly_minor_excess_bound
#print axioms LowCharRank.proj_poly_minor_excess_bound
#print axioms LowCharRank.quarticBudget
#print axioms LowCharRank.quarticBudget_114_optimal
#print axioms LowCharRank.quarticBudget_exact_margin
#print axioms LowCharRank.schurCorrectionTerms
#print axioms LowCharRank.schurCorrectionTerms_length
#print axioms LowCharRank.schur_uv_exact
#print axioms LowCharRank.seven_step_cost_f16
#print axioms LowCharRank.seven_step_cost_telescoping_f16
#print axioms LowCharRank.seven_step_decay_f16
#print axioms LowCharRank.splitBudget
#print axioms LowCharRank.sumPR4Terms
#print axioms LowCharRank.sumPR4Terms_append
#print axioms LowCharRank.t4Add
#print axioms LowCharRank.t4Add_assoc
#print axioms LowCharRank.t4Add_comm
#print axioms LowCharRank.t4Add_zero
#print axioms LowCharRank.t4Neg
#print axioms LowCharRank.t4Sub
#print axioms LowCharRank.t4Sub_add_cancel
#print axioms LowCharRank.t4Zero
#print axioms LowCharRank.t4Zero_add
#print axioms LowCharRank.t4_eq_zero_of_full_zeroCount
#print axioms LowCharRank.truncMatInvNormalized
#print axioms LowCharRank.truncMatMul
#print axioms LowCharRank.truncMatMul_inv_normalized
#print axioms LowCharRank.truncMatSub
#print axioms LowCharRank.uniformization_shift_avg
#print axioms LowCharRank.uniformization_two_stage_nat
#print axioms LowCharRank.xSliceMat
#print axioms LowCharRank.ySliceMat
#print axioms LowCharRank.zeroCountT4
#print axioms LowCharRank.zeroCountT4_eq_sum_pow_nullity
#print axioms LowCharRank.zeroCountT4_le_total

-- LowCharRank.F16Descent (41 theorems, 34 defs/types)
#print axioms LowCharRank.analytic_rank_ext_f16_nat
#print axioms LowCharRank.appendVec
#print axioms LowCharRank.chiPullMat
#print axioms LowCharRank.descendPR4List
#print axioms LowCharRank.descendPR4List_length
#print axioms LowCharRank.descendPR4List_sound
#print axioms LowCharRank.descendPR4Term
#print axioms LowCharRank.descendPR4Term_length
#print axioms LowCharRank.descendPR4Term_sound
#print axioms LowCharRank.directSumPowT4
#print axioms LowCharRank.directSumT4
#print axioms LowCharRank.extF2ToF16
#print axioms LowCharRank.f16Basis
#print axioms LowCharRank.f16Chi
#print axioms LowCharRank.f16Chi_add
#print axioms LowCharRank.f16Coord
#print axioms LowCharRank.f16Coord0_f2ToF16
#print axioms LowCharRank.f16Coord0_mul_decomp
#print axioms LowCharRank.f16Coord_add
#print axioms LowCharRank.f16Coord_pack
#print axioms LowCharRank.f16EvalS
#print axioms LowCharRank.f16EvalS_add
#print axioms LowCharRank.f16LagrangeWeight
#print axioms LowCharRank.f16Out
#print axioms LowCharRank.f16Phi
#print axioms LowCharRank.f16Phi_add
#print axioms LowCharRank.f16Psi
#print axioms LowCharRank.f16Psi_add
#print axioms LowCharRank.f16ScaleF2
#print axioms LowCharRank.f16Triple_rank24_exact
#print axioms LowCharRank.f4Bit0
#print axioms LowCharRank.f4Bit1
#print axioms LowCharRank.f4Chi
#print axioms LowCharRank.f4Chi_add
#print axioms LowCharRank.f4Out
#print axioms LowCharRank.f4Phi
#print axioms LowCharRank.f4Phi_add
#print axioms LowCharRank.f4Psi
#print axioms LowCharRank.f4Psi_add
#print axioms LowCharRank.f4ScaleF2
#print axioms LowCharRank.f4Triple_rank6_exact
#print axioms LowCharRank.isZeroVec_f16_iff_lambda
#print axioms LowCharRank.lamPullMat
#print axioms LowCharRank.lambdaExtT4
#print axioms LowCharRank.lambdaExtT4_eq_pullback_directSum24
#print axioms LowCharRank.matVecMul_directSumT4
#print axioms LowCharRank.matVecMul_lambdaExtT4
#print axioms LowCharRank.order4_f2_descent_closure
#print axioms LowCharRank.order4_f2_pr_le_2736_ar_nat
#print axioms LowCharRank.packF16
#print axioms LowCharRank.packF16Vec
#print axioms LowCharRank.packF16_unpack
#print axioms LowCharRank.pack_unpack_vec
#print axioms LowCharRank.phiPullMat
#print axioms LowCharRank.pr4_descent_f16_to_f2
#print axioms LowCharRank.psiPullMat
#print axioms LowCharRank.pullbackW
#print axioms LowCharRank.pullbackX
#print axioms LowCharRank.pullbackY
#print axioms LowCharRank.pullbackZ
#print axioms LowCharRank.sumVec_add_dim
#print axioms LowCharRank.sumVec_cast
#print axioms LowCharRank.sumVec_f2_mul4_eq_f16
#print axioms LowCharRank.unpackF16Vec
#print axioms LowCharRank.unpack_pack_vec
#print axioms LowCharRank.zeroCountT4_directSum
#print axioms LowCharRank.zeroCountT4_directSumPow
#print axioms LowCharRank.zeroCountT4_eq_xSlice_sum
#print axioms LowCharRank.zeroCountT4_eq_ySlice_sum
#print axioms LowCharRank.zeroCountT4_lambdaExt_eq_ext
#print axioms LowCharRank.zeroCountT4_pullback4
#print axioms LowCharRank.zeroCountT4_pullbackW
#print axioms LowCharRank.zeroCountT4_pullbackX
#print axioms LowCharRank.zeroCountT4_pullbackY
#print axioms LowCharRank.zeroCountT4_pullbackZ

-- LowCharRank.NonClassicalPoly (69 theorems, 17 defs/types)
#print axioms LowCharRank.HasTZDeg
#print axioms LowCharRank.Phase16
#print axioms LowCharRank.Phase8
#print axioms LowCharRank.Phase9
#print axioms LowCharRank.albert_image_containment_rank_le
#print axioms LowCharRank.albert_span_implies_ker_sub
#print axioms LowCharRank.binLinComb
#print axioms LowCharRank.binLinComb_linear
#print axioms LowCharRank.binary_telescoping
#print axioms LowCharRank.cauchy_schwarz_nat
#print axioms LowCharRank.cubic_rank_budget_nat
#print axioms LowCharRank.delta3_f2_values_04
#print axioms LowCharRank.deltaPhase
#print axioms LowCharRank.deltaPhase_add
#print axioms LowCharRank.deltaPhase_cocycle
#print axioms LowCharRank.deltaPhase_comm
#print axioms LowCharRank.deltaPhase_const
#print axioms LowCharRank.deltaPhase_f2_self_twice
#print axioms LowCharRank.deltaPhase_f3_self_thrice
#print axioms LowCharRank.deltaPhase_iotaMulF2_one
#print axioms LowCharRank.deltaPhase_iotaMulF2_zero
#print axioms LowCharRank.deltaPhase_mulNat
#print axioms LowCharRank.deltaPhase_neg
#print axioms LowCharRank.deltaPhase_sub
#print axioms LowCharRank.deltaPhase_zero_dir
#print axioms LowCharRank.finAdd
#print axioms LowCharRank.finAdd_assoc
#print axioms LowCharRank.finAdd_comm
#print axioms LowCharRank.finAdd_eq_zero_iff
#print axioms LowCharRank.finAdd_left_comm
#print axioms LowCharRank.finAdd_neg_self
#print axioms LowCharRank.finAdd_sub_cancel
#print axioms LowCharRank.finAdd_zero
#print axioms LowCharRank.finMulNat
#print axioms LowCharRank.finMulNat_add
#print axioms LowCharRank.finMulNat_mod_zero
#print axioms LowCharRank.finMulNat_mul
#print axioms LowCharRank.finMulNat_neg
#print axioms LowCharRank.finMulNat_one
#print axioms LowCharRank.finMulNat_sub
#print axioms LowCharRank.finMulNat_succ
#print axioms LowCharRank.finMulNat_two
#print axioms LowCharRank.finMulNat_zero
#print axioms LowCharRank.finNeg
#print axioms LowCharRank.finNeg_add
#print axioms LowCharRank.finNeg_add_self
#print axioms LowCharRank.finNeg_eq_zero_iff
#print axioms LowCharRank.finNeg_neg
#print axioms LowCharRank.finNeg_zero
#print axioms LowCharRank.finSub
#print axioms LowCharRank.finSub_add_cancel
#print axioms LowCharRank.finSub_eq_zero_iff
#print axioms LowCharRank.finSub_self
#print axioms LowCharRank.finSub_zero
#print axioms LowCharRank.finZero
#print axioms LowCharRank.finZero.congr_simp
#print axioms LowCharRank.finZero_add
#print axioms LowCharRank.hasTZDeg_add
#print axioms LowCharRank.hasTZDeg_comp_linear
#print axioms LowCharRank.hasTZDeg_const
#print axioms LowCharRank.hasTZDeg_f2_mul2_drop
#print axioms LowCharRank.hasTZDeg_f2_pow2_delta_zero
#print axioms LowCharRank.hasTZDeg_iotaMulF2
#print axioms LowCharRank.hasTZDeg_iotaMul_phase16
#print axioms LowCharRank.hasTZDeg_iotaMul_phase8
#print axioms LowCharRank.hasTZDeg_mono
#print axioms LowCharRank.hasTZDeg_mulNat
#print axioms LowCharRank.hasTZDeg_neg
#print axioms LowCharRank.hasTZDeg_shift
#print axioms LowCharRank.hasTZDeg_sub
#print axioms LowCharRank.iotaMulF2
#print axioms LowCharRank.nonclassical_cubic_f2_atom_le_tau
#print axioms LowCharRank.nonclassical_cubic_f2_decomp
#print axioms LowCharRank.partialLift
#print axioms LowCharRank.partialLift_linear
#print axioms LowCharRank.sharp_bias_to_ar_d3_nat
#print axioms LowCharRank.sharp_bias_to_ar_d4_nat
#print axioms LowCharRank.sumFinMod
#print axioms LowCharRank.sumFinMod_add
#print axioms LowCharRank.sumFinMod_congr
#print axioms LowCharRank.ternary_one_atom_elimination
#print axioms LowCharRank.topDeriv3F2
#print axioms LowCharRank.topDeriv3F2_diag_sym
#print axioms LowCharRank.topDeriv3F3
#print axioms LowCharRank.topDeriv4F2
#print axioms LowCharRank.topDeriv4F2_diag_integrability

-- LowCharRank.QuarticIntegration (29 theorems, 18 defs/types)
#print axioms LowCharRank.HasBilinearPolar
#print axioms LowCharRank.LinIndepOn
#print axioms LowCharRank.deltaF2
#print axioms LowCharRank.diag_functional_linear_f2
#print axioms LowCharRank.equivariant_codim_budget
#print axioms LowCharRank.evalPair12
#print axioms LowCharRank.evalPair13
#print axioms LowCharRank.evalPair14
#print axioms LowCharRank.grand_thm_B3_cleared_ar_nat
#print axioms LowCharRank.grand_thm_B3_cleared_bias_nat
#print axioms LowCharRank.halfLift
#print axioms LowCharRank.hamWeight
#print axioms LowCharRank.hasTZDeg3_fourteen_S1
#print axioms LowCharRank.hasTZDeg3_two_hamWeight
#print axioms LowCharRank.hasTZDeg3_two_iota_linear
#print axioms LowCharRank.iotaF2
#print axioms LowCharRank.isotropic_subspace_rank_bound
#print axioms LowCharRank.lemma7_amortized_codim
#print axioms LowCharRank.lemma7_kernel_vanishing
#print axioms LowCharRank.lemma7_transposition_kernel_vanishing
#print axioms LowCharRank.lemma8_divided_square_primitive
#print axioms LowCharRank.offdiag_product_rule_phase16
#print axioms LowCharRank.pf2
#print axioms LowCharRank.quarterLift
#print axioms LowCharRank.quartic_rank_bounds_nat
#print axioms LowCharRank.quartic_strength_bias_chained_nat
#print axioms LowCharRank.quartic_telescoping_phase16
#print axioms LowCharRank.s2PolarMat
#print axioms LowCharRank.s2PolarMat_rank_even
#print axioms LowCharRank.s2PolarMat_rank_ge
#print axioms LowCharRank.s2PolarMat_sq_id_even
#print axioms LowCharRank.s4BitExtract
#print axioms LowCharRank.s4_classical_strength_lower_bound
#print axioms LowCharRank.s4_exact_nonclassical_rank_one
#print axioms LowCharRank.s4_nonclassical_decomp_exact
#print axioms LowCharRank.s4_nonclassical_rank_le_one
#print axioms LowCharRank.s4_not_tzDeg3_of_ge4
#print axioms LowCharRank.s4_single_factor_extract
#print axioms LowCharRank.s4_two_gen_equivariance
#print axioms LowCharRank.s4_zero_of_lt4
#print axioms LowCharRank.single_bit_quarter_collapse
#print axioms LowCharRank.symPair
#print axioms LowCharRank.symS1
#print axioms LowCharRank.symS2
#print axioms LowCharRank.symS4
#print axioms LowCharRank.sym_pairing_diag_eval_f2
#print axioms LowCharRank.twoHamWeight

-- Fail-closed environment-wide Lean.collectAxioms sweep + dynamic public count cross-check
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound]
  let isAux (n : Name) : Bool :=
    if n.isInternal then true
    else
      let s := n.toString
      let parts := s.splitOn "."
      let last := parts.getLast!
      let auxSuffixes : List String := [
        "rec", "recOn", "casesOn", "brecOn", "binductionOn", "below", "ibelow",
        "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx", "elim",
        "sizeOf_spec", "eq_def", "eq_unfold", "induct", "fun_cases", "inj", "injEq"
      ]
      let auxPrefixes : List String := [
        "match_", "proof_", "_private", "_unsafe_rec", "_cstage", "_closed",
        "_boxed", "_redArg"
      ]
      let isEqNum (t : String) : Bool :=
        t.startsWith "eq_" && !(t.drop 3).isEmpty && (t.drop 3).all Char.isDigit
      auxSuffixes.contains last ||
      isEqNum last ||
      auxPrefixes.any (fun p => last.startsWith p) ||
      parts.any (fun part => part == "_private" || part.startsWith "match_" || part.startsWith "proof_")
  let listedPublic : List Name := [
    `LowCharRank.F16,
    `LowCharRank.F2,
    `LowCharRank.F3,
    `LowCharRank.F4,
    `LowCharRank.FMat,
    `LowCharRank.FVec,
    `LowCharRank.FinField,
    `LowCharRank.FinField.add,
    `LowCharRank.FinField.add_assoc,
    `LowCharRank.FinField.add_comm,
    `LowCharRank.FinField.add_left_cancel,
    `LowCharRank.FinField.add_left_comm,
    `LowCharRank.FinField.add_mul,
    `LowCharRank.FinField.add_neg_self,
    `LowCharRank.FinField.add_right_cancel,
    `LowCharRank.FinField.add_sub_cancel,
    `LowCharRank.FinField.add_zero,
    `LowCharRank.FinField.decEq,
    `LowCharRank.FinField.elems,
    `LowCharRank.FinField.elems_indexOf,
    `LowCharRank.FinField.eq_neg_of_add_eq_zero,
    `LowCharRank.FinField.indexOf,
    `LowCharRank.FinField.indexOf_elems,
    `LowCharRank.FinField.inv,
    `LowCharRank.FinField.inv_mul_cancel,
    `LowCharRank.FinField.inv_zero,
    `LowCharRank.FinField.isZero,
    `LowCharRank.FinField.mk,
    `LowCharRank.FinField.mul,
    `LowCharRank.FinField.mul_add,
    `LowCharRank.FinField.mul_assoc,
    `LowCharRank.FinField.mul_comm,
    `LowCharRank.FinField.mul_eq_zero_iff,
    `LowCharRank.FinField.mul_inv_cancel,
    `LowCharRank.FinField.mul_left_comm,
    `LowCharRank.FinField.mul_neg,
    `LowCharRank.FinField.mul_one,
    `LowCharRank.FinField.mul_sub,
    `LowCharRank.FinField.mul_zero,
    `LowCharRank.FinField.neg,
    `LowCharRank.FinField.neg_add,
    `LowCharRank.FinField.neg_add_self,
    `LowCharRank.FinField.neg_mul,
    `LowCharRank.FinField.neg_neg,
    `LowCharRank.FinField.neg_zero,
    `LowCharRank.FinField.one,
    `LowCharRank.FinField.one_mul,
    `LowCharRank.FinField.one_ne_zero,
    `LowCharRank.FinField.q,
    `LowCharRank.FinField.q_ge_two,
    `LowCharRank.FinField.q_pos,
    `LowCharRank.FinField.sub,
    `LowCharRank.FinField.sub_add_cancel,
    `LowCharRank.FinField.sub_eq_zero_iff,
    `LowCharRank.FinField.sub_mul,
    `LowCharRank.FinField.sub_self,
    `LowCharRank.FinField.sub_zero,
    `LowCharRank.FinField.zero,
    `LowCharRank.FinField.zero_add,
    `LowCharRank.FinField.zero_mul,
    `LowCharRank.KernelCert,
    `LowCharRank.KernelCert.basis,
    `LowCharRank.KernelCert.basis_free_diag,
    `LowCharRank.KernelCert.basis_support_pivot,
    `LowCharRank.KernelCert.coord,
    `LowCharRank.KernelCert.coord_def,
    `LowCharRank.KernelCert.coord_left_inverse,
    `LowCharRank.KernelCert.free,
    `LowCharRank.KernelCert.freeCols,
    `LowCharRank.KernelCert.freeCols_inj,
    `LowCharRank.KernelCert.freeCols_not_pivot,
    `LowCharRank.KernelCert.isPivot,
    `LowCharRank.KernelCert.kernel_complete,
    `LowCharRank.KernelCert.kernel_sound,
    `LowCharRank.KernelCert.mk,
    `LowCharRank.KernelCert.pivot_count,
    `LowCharRank.KernelCert.rank,
    `LowCharRank.KernelCert.rank_le_rows,
    `LowCharRank.KernelCert.size_eq,
    `LowCharRank.amgm_nat,
    `LowCharRank.amgm_nat_strict,
    `LowCharRank.beqFin,
    `LowCharRank.beqFin_comm,
    `LowCharRank.beqFin_false_iff,
    `LowCharRank.beqFin_self,
    `LowCharRank.beqFin_true_iff,
    `LowCharRank.beqVec,
    `LowCharRank.beqVec_true_iff,
    `LowCharRank.countFin,
    `LowCharRank.countFin_clear_true,
    `LowCharRank.countFin_congr,
    `LowCharRank.countFin_disjoint_add,
    `LowCharRank.countFin_false,
    `LowCharRank.countFin_ge_of_inj,
    `LowCharRank.countFin_le_n,
    `LowCharRank.countFin_set_true,
    `LowCharRank.countFin_true,
    `LowCharRank.countNe,
    `LowCharRank.countNe_append,
    `LowCharRank.countVec,
    `LowCharRank.countVec_kernel_eq_pow,
    `LowCharRank.deltaF,
    `LowCharRank.deltaF_comm,
    `LowCharRank.dotF,
    `LowCharRank.extendKernelCert,
    `LowCharRank.f16Add,
    `LowCharRank.f16Add_assoc,
    `LowCharRank.f16Add_comm,
    `LowCharRank.f16Add_self,
    `LowCharRank.f16Fst,
    `LowCharRank.f16Inv,
    `LowCharRank.f16Mul,
    `LowCharRank.f16Mul_add,
    `LowCharRank.f16Mul_assoc,
    `LowCharRank.f16Mul_comm,
    `LowCharRank.f16Mul_inv_cancel,
    `LowCharRank.f16OfF4,
    `LowCharRank.f16OfF4_fst,
    `LowCharRank.f16OfF4_snd,
    `LowCharRank.f16One_mul,
    `LowCharRank.f16Snd,
    `LowCharRank.f16Zero_add,
    `LowCharRank.f16_eta,
    `LowCharRank.f16_ext,
    `LowCharRank.f2ToF16,
    `LowCharRank.f3Add,
    `LowCharRank.f3Inv,
    `LowCharRank.f3Mul,
    `LowCharRank.f3Neg,
    `LowCharRank.f4Add,
    `LowCharRank.f4Add_assoc,
    `LowCharRank.f4Add_comm,
    `LowCharRank.f4Add_mul,
    `LowCharRank.f4Add_self,
    `LowCharRank.f4Add_zero_left,
    `LowCharRank.f4Inv,
    `LowCharRank.f4Mul,
    `LowCharRank.f4Mul_add,
    `LowCharRank.f4Mul_assoc,
    `LowCharRank.f4Mul_comm,
    `LowCharRank.f4Mul_one_left,
    `LowCharRank.f4Mul_zero_left,
    `LowCharRank.finToList,
    `LowCharRank.finToList_length,
    `LowCharRank.finToList_prod,
    `LowCharRank.finToList_sum,
    `LowCharRank.findFin,
    `LowCharRank.findFin_none,
    `LowCharRank.findFin_some,
    `LowCharRank.initVec,
    `LowCharRank.instDecEqFVec,
    `LowCharRank.instDecEqOfFinField,
    `LowCharRank.instFinFieldF16,
    `LowCharRank.instFinFieldF2,
    `LowCharRank.instFinFieldF3,
    `LowCharRank.instFinFieldF4,
    `LowCharRank.isZeroVec,
    `LowCharRank.isZeroVec_false_iff,
    `LowCharRank.isZeroVec_true_iff,
    `LowCharRank.kernelCertZero,
    `LowCharRank.listProd,
    `LowCharRank.listProd_append,
    `LowCharRank.listProd_eq_pow_of_countNe_zero,
    `LowCharRank.listProd_replicate,
    `LowCharRank.listSum,
    `LowCharRank.listSum_append,
    `LowCharRank.listSum_eq_mul_of_all_le,
    `LowCharRank.listSum_ge_mul_of_all_ge,
    `LowCharRank.listSum_gt_mul_of_all_ge_exists_gt,
    `LowCharRank.listSum_lt_mul_of_all_le_exists_lt,
    `LowCharRank.listSum_replicate,
    `LowCharRank.list_amgm,
    `LowCharRank.list_amgm_aux,
    `LowCharRank.list_amgm_strict,
    `LowCharRank.matAdd,
    `LowCharRank.matId,
    `LowCharRank.matMul,
    `LowCharRank.matMul_assoc,
    `LowCharRank.matMul_id_left,
    `LowCharRank.matMul_id_right,
    `LowCharRank.matMul_vec,
    `LowCharRank.matNullity,
    `LowCharRank.matRank,
    `LowCharRank.matRank_eq_zero_iff,
    `LowCharRank.matRank_id,
    `LowCharRank.matRank_le_cols,
    `LowCharRank.matRank_le_rows,
    `LowCharRank.matRank_mul_le_left,
    `LowCharRank.matRank_mul_le_right,
    `LowCharRank.matRank_trans,
    `LowCharRank.matRank_trans_le,
    `LowCharRank.matRank_zero,
    `LowCharRank.matScale,
    `LowCharRank.matTrans,
    `LowCharRank.matVecMul,
    `LowCharRank.matVecMul_add,
    `LowCharRank.matVecMul_id,
    `LowCharRank.matVecMul_matAdd,
    `LowCharRank.matVecMul_scale,
    `LowCharRank.matVecMul_zero,
    `LowCharRank.matVecMul_zeroMat,
    `LowCharRank.matZero,
    `LowCharRank.mem_finToList_iff,
    `LowCharRank.mem_repList_iff,
    `LowCharRank.nat_le_of_pow_le,
    `LowCharRank.nat_lt_of_pow_lt,
    `LowCharRank.prodFin,
    `LowCharRank.prodFin_congr,
    `LowCharRank.prodFin_le,
    `LowCharRank.prodFin_mul_left,
    `LowCharRank.prodFin_pow_base,
    `LowCharRank.rank_le_of_kernel_sub,
    `LowCharRank.rank_nullity_rect,
    `LowCharRank.repList,
    `LowCharRank.repList_length,
    `LowCharRank.repList_prod,
    `LowCharRank.repList_sum,
    `LowCharRank.rrefKernelCert,
    `LowCharRank.skipFin,
    `LowCharRank.skipFin_inj,
    `LowCharRank.skipFin_ne,
    `LowCharRank.snocVec,
    `LowCharRank.snocVec_add,
    `LowCharRank.snocVec_init_last,
    `LowCharRank.sumF,
    `LowCharRank.sumF_add,
    `LowCharRank.sumF_congr,
    `LowCharRank.sumF_delta_left,
    `LowCharRank.sumF_delta_right,
    `LowCharRank.sumF_mul_left,
    `LowCharRank.sumF_mul_right,
    `LowCharRank.sumF_neg,
    `LowCharRank.sumF_skip,
    `LowCharRank.sumF_sub,
    `LowCharRank.sumF_swap,
    `LowCharRank.sumF_zero,
    `LowCharRank.sumFin,
    `LowCharRank.sumFin_add,
    `LowCharRank.sumFin_bij,
    `LowCharRank.sumFin_congr,
    `LowCharRank.sumFin_const,
    `LowCharRank.sumFin_le,
    `LowCharRank.sumFin_mul_left,
    `LowCharRank.sumVec,
    `LowCharRank.sumVec_add,
    `LowCharRank.sumVec_congr,
    `LowCharRank.sumVec_const,
    `LowCharRank.sumVec_delta,
    `LowCharRank.sumVec_kernel_eq,
    `LowCharRank.sumVec_le,
    `LowCharRank.sumVec_mul_left,
    `LowCharRank.sumVec_shift_inv,
    `LowCharRank.sumVec_swap,
    `LowCharRank.unitVec,
    `LowCharRank.vecAdd,
    `LowCharRank.vecAdd_assoc,
    `LowCharRank.vecAdd_comm,
    `LowCharRank.vecAdd_neg_self,
    `LowCharRank.vecAdd_zero_left,
    `LowCharRank.vecAdd_zero_right,
    `LowCharRank.vecNeg,
    `LowCharRank.vecScale,
    `LowCharRank.vecSub,
    `LowCharRank.vecZero,
    `LowCharRank.weighted_amgm_nat,
    `LowCharRank.weighted_amgm_nat_strict,
    `LowCharRank.CoverData,
    `LowCharRank.CoverData.U,
    `LowCharRank.CoverData.V,
    `LowCharRank.CoverData.c1,
    `LowCharRank.CoverData.c2,
    `LowCharRank.CoverData.mk,
    `LowCharRank.CoverDataValid,
    `LowCharRank.HasMatrixCover,
    `LowCharRank.appendVec_fst_snd,
    `LowCharRank.appendVec_snoc,
    `LowCharRank.buildCoverDataAux,
    `LowCharRank.buildCoverDataAux_spec,
    `LowCharRank.buildMatrixCover,
    `LowCharRank.buildMatrixCover_spec,
    `LowCharRank.colOverlap,
    `LowCharRank.concatVec,
    `LowCharRank.dotF_matVecMul_trans,
    `LowCharRank.findVec,
    `LowCharRank.findVec_none,
    `LowCharRank.findVec_some,
    `LowCharRank.fstVec,
    `LowCharRank.fstVec_appendVec,
    `LowCharRank.hconcat,
    `LowCharRank.matAdd_zero_r,
    `LowCharRank.matMul_add_left,
    `LowCharRank.matMul_add_right,
    `LowCharRank.matMul_hconcat_vconcat,
    `LowCharRank.matMul_zero_l,
    `LowCharRank.matRank_add_le,
    `LowCharRank.matRank_hconcat_le,
    `LowCharRank.matRank_left_kernelBasis_mul,
    `LowCharRank.matRank_mul_kernelBasis,
    `LowCharRank.matRank_vconcat_add_eq,
    `LowCharRank.matRank_vconcat_add_hconcat_le,
    `LowCharRank.matRank_vconcat_le,
    `LowCharRank.matTrans_hconcat,
    `LowCharRank.matTrans_mul,
    `LowCharRank.matTrans_vconcat,
    `LowCharRank.matVecMul_hconcat_append,
    `LowCharRank.matVecMul_vconcat_eq_zero_iff,
    `LowCharRank.matrix_space_cover_avg,
    `LowCharRank.pivRowsList,
    `LowCharRank.pivRowsList_length,
    `LowCharRank.pivRowsMat,
    `LowCharRank.pivRowsMat_ker_bwd,
    `LowCharRank.pivRowsMat_ker_fwd,
    `LowCharRank.pow_inj_exp,
    `LowCharRank.pow_strict_mono_exp,
    `LowCharRank.rank_sum_overlaps,
    `LowCharRank.rowOverlap,
    `LowCharRank.sndVec,
    `LowCharRank.sndVec_appendVec,
    `LowCharRank.sumF_append,
    `LowCharRank.sumVec_append,
    `LowCharRank.sumVec_mul_right,
    `LowCharRank.vconcat,
    `LowCharRank.HasQwLinLe,
    `LowCharRank.HasSliceRankLe,
    `LowCharRank.HasZeroBox,
    `LowCharRank.Tensor3,
    `LowCharRank.argminFin,
    `LowCharRank.argminFin_le,
    `LowCharRank.argminVec,
    `LowCharRank.argminVec_le,
    `LowCharRank.concatFinList,
    `LowCharRank.concatFinList_length,
    `LowCharRank.concatFinList_prod,
    `LowCharRank.concatFinList_sum,
    `LowCharRank.contract12,
    `LowCharRank.contract12_eq_slice2,
    `LowCharRank.evalT,
    `LowCharRank.evalT_eq_dotF_slice1,
    `LowCharRank.evalT_tripartite,
    `LowCharRank.grand_theorem_b1_constructive,
    `LowCharRank.grand_theorem_b1_sr_le_3ar,
    `LowCharRank.grand_theorem_b1_strict,
    `LowCharRank.mem_concatFinList_iff,
    `LowCharRank.mem_repVecList_iff,
    `LowCharRank.prodVec,
    `LowCharRank.prodVec_congr,
    `LowCharRank.prodVec_mul_left,
    `LowCharRank.prodVec_pow_base,
    `LowCharRank.prodVec_pow_split,
    `LowCharRank.qw_lin_le_sr,
    `LowCharRank.qw_lin_lt_three_ar,
    `LowCharRank.repVecList,
    `LowCharRank.repVecList_length,
    `LowCharRank.repVecList_prod,
    `LowCharRank.repVecList_sum,
    `LowCharRank.slice1,
    `LowCharRank.slice1_add,
    `LowCharRank.slice1_unitVec,
    `LowCharRank.slice1_zero,
    `LowCharRank.slice2,
    `LowCharRank.sliceBoxCost,
    `LowCharRank.sliceBoxCost_bound,
    `LowCharRank.sliceBoxCost_valid,
    `LowCharRank.sr_le_three_qw_lin,
    `LowCharRank.sr_le_tripartite_qw_lin,
    `LowCharRank.sumVec_ge_point,
    `LowCharRank.sum_rank1_over_Z,
    `LowCharRank.tripartiteTensor,
    `LowCharRank.tripartite_qw_lin_le_sr,
    `LowCharRank.weighted_amgm_vec,
    `LowCharRank.weighted_amgm_vec_strict,
    `LowCharRank.zeroCount,
    `LowCharRank.zeroCount_eq_sum_a,
    `LowCharRank.zeroCount_eq_sum_b,
    `LowCharRank.zeroCount_pos,
    `LowCharRank.IsVanishSym,
    `LowCharRank.T_O710,
    `LowCharRank.U_O710_iso,
    `LowCharRank.adj3,
    `LowCharRank.allPow2,
    `LowCharRank.allPow2_sound,
    `LowCharRank.compare_exchange_12,
    `LowCharRank.compare_exchange_23,
    `LowCharRank.det2,
    `LowCharRank.det3,
    `LowCharRank.det3Tensor,
    `LowCharRank.det3Tensor_zeroCount,
    `LowCharRank.det3_ne_zero_imp_rank3,
    `LowCharRank.diag3Tensor,
    `LowCharRank.diag3_zeroCount,
    `LowCharRank.evalT_add1,
    `LowCharRank.evalT_add2,
    `LowCharRank.evalT_add3,
    `LowCharRank.fin2_all,
    `LowCharRank.fin3_all,
    `LowCharRank.fin7_all,
    `LowCharRank.isO710Triple,
    `LowCharRank.maskNatToVec7,
    `LowCharRank.maskToVec7,
    `LowCharRank.matRank_le_of_vanish_subspaces,
    `LowCharRank.matRank_scale,
    `LowCharRank.mem_image_of_left_kernel_zero,
    `LowCharRank.o710ContractZeroBool,
    `LowCharRank.o710NatZero,
    `LowCharRank.o710Third,
    `LowCharRank.o710_has_qw_lin_3,
    `LowCharRank.o710_has_rank_4_slice,
    `LowCharRank.o710_min_nonzero_rank_ge_4,
    `LowCharRank.o710_not_qw_lin_2,
    `LowCharRank.o710_sr_eq_7_lt_9,
    `LowCharRank.o710_sym,
    `LowCharRank.o710_zeroCount_eq_760,
    `LowCharRank.rankCount3,
    `LowCharRank.rankCount3_sum,
    `LowCharRank.sharp_3x3x3_all_fq_of_regimes,
    `LowCharRank.sharp_3x3x3_crossover_witness,
    `LowCharRank.sr3_imp_rankCount3_zero_eq_1,
    `LowCharRank.sr3_imp_slice1_inj,
    `LowCharRank.sr3_two_indep_rank1_comb_rank2,
    `LowCharRank.subspace_cap_sum_codim,
    `LowCharRank.sumPow2,
    `LowCharRank.sumPow2_congr,
    `LowCharRank.sumVec7_eq_sumPow2,
    `LowCharRank.symmetric_flag_zero_box,
    `LowCharRank.symmetric_sr_ge_min_tau_rho,
    `LowCharRank.vec7_eq_maskToVec7,
    `LowCharRank.zeroCount_3x3x3_eq21,
    `LowCharRank.zeroCount_3x3x3_eq_hist,
    `LowCharRank.F2_add_self,
    `LowCharRank.IsCubicWithTensor,
    `LowCharRank.IsQuadWithBilinear,
    `LowCharRank.cauchy_schwarz_vec,
    `LowCharRank.collisionDefectNum,
    `LowCharRank.collisionDefectNum_add,
    `LowCharRank.deriv1,
    `LowCharRank.dotF_add_left,
    `LowCharRank.dotF_add_right,
    `LowCharRank.dotF_append,
    `LowCharRank.dotF_snoc,
    `LowCharRank.dotF_zero_left,
    `LowCharRank.dotF_zero_right,
    `LowCharRank.flat_spectrum_sum_sq_eq,
    `LowCharRank.fourierL1Num,
    `LowCharRank.fourierL1Num_add_le,
    `LowCharRank.fourierL1Num_ge_pow,
    `LowCharRank.fourierL1Num_shift,
    `LowCharRank.grand_theorem_b4_ar_lower_bound,
    `LowCharRank.grand_theorem_b4_combined_lower_bound,
    `LowCharRank.grand_theorem_b4_deriv_spectral_id,
    `LowCharRank.grand_theorem_b4_max_rk_lower_bound,
    `LowCharRank.grand_theorem_b4_weyl_defect_bridge,
    `LowCharRank.holder_l2_l1_l4,
    `LowCharRank.int_natAbs_pow4,
    `LowCharRank.int_natAbs_sq,
    `LowCharRank.isQuad_deriv1,
    `LowCharRank.moment_sq_le_one_three,
    `LowCharRank.parseval_walshInt,
    `LowCharRank.quad_fourierL1Num_sq,
    `LowCharRank.quad_walsh_fourth_moment,
    `LowCharRank.quad_walsh_sq_dichotomy,
    `LowCharRank.sepBentCubic,
    `LowCharRank.sepBentCubic_fourierL1Num,
    `LowCharRank.sepBentCubic_isCubicWithTensor,
    `LowCharRank.sepBentCubic_walsh_exact,
    `LowCharRank.sepBentTensor,
    `LowCharRank.sepBentTensor_qw_lin_le_1,
    `LowCharRank.sepBentTensor_sr_le_3,
    `LowCharRank.sepMaskCubic,
    `LowCharRank.sepMaskCubic_fourierL1Num,
    `LowCharRank.sepMaskCubic_walsh_abs,
    `LowCharRank.signF2,
    `LowCharRank.signF2_add,
    `LowCharRank.signF2_natAbs,
    `LowCharRank.signF2_sq,
    `LowCharRank.sumFinInt,
    `LowCharRank.sumFinInt_add,
    `LowCharRank.sumFinInt_congr,
    `LowCharRank.sumFinInt_const,
    `LowCharRank.sumFinInt_mul_left,
    `LowCharRank.sumFinInt_mul_right,
    `LowCharRank.sumFinInt_natAbs_le,
    `LowCharRank.sumFinInt_ofNat,
    `LowCharRank.sumFinInt_swap,
    `LowCharRank.sumVecInt,
    `LowCharRank.sumVecInt_add,
    `LowCharRank.sumVecInt_append,
    `LowCharRank.sumVecInt_char_orth,
    `LowCharRank.sumVecInt_congr,
    `LowCharRank.sumVecInt_const,
    `LowCharRank.sumVecInt_delta,
    `LowCharRank.sumVecInt_hom_dichotomy,
    `LowCharRank.sumVecInt_kernel_eq,
    `LowCharRank.sumVecInt_mul_left,
    `LowCharRank.sumVecInt_mul_right,
    `LowCharRank.sumVecInt_natAbs_le,
    `LowCharRank.sumVecInt_ofNat,
    `LowCharRank.sumVecInt_shift_inv,
    `LowCharRank.sumVecInt_swap,
    `LowCharRank.sumVec_F2_succ,
    `LowCharRank.vecAdd_self_F2,
    `LowCharRank.walshInt,
    `LowCharRank.walshInt_convolution,
    `LowCharRank.walshInt_fourth_moment,
    `LowCharRank.walshInt_inversion,
    `LowCharRank.HasPR4,
    `LowCharRank.PR4Term,
    `LowCharRank.PR4Term.ctorElim,
    `LowCharRank.PR4Term.ctorElimType,
    `LowCharRank.PR4Term.pair12,
    `LowCharRank.PR4Term.pair13,
    `LowCharRank.PR4Term.pair14,
    `LowCharRank.PR4Term.sliceW,
    `LowCharRank.PR4Term.sliceX,
    `LowCharRank.PR4Term.sliceY,
    `LowCharRank.PR4Term.sliceZ,
    `LowCharRank.Tensor4,
    `LowCharRank.TruncMat,
    `LowCharRank.TruncMat.m00,
    `LowCharRank.TruncMat.m01,
    `LowCharRank.TruncMat.m10,
    `LowCharRank.TruncMat.m11,
    `LowCharRank.TruncMat.mk,
    `LowCharRank.evalPR4Term,
    `LowCharRank.evalT4,
    `LowCharRank.gibbs_first_slot_exact,
    `LowCharRank.gibbs_matrix_rank_exact,
    `LowCharRank.gibbs_second_slot_exact,
    `LowCharRank.hasPR4_add,
    `LowCharRank.hasPR4_mono,
    `LowCharRank.hasPR4_zero,
    `LowCharRank.hasPR4_zero_of_full_zeroCount,
    `LowCharRank.kernel_interp_f16,
    `LowCharRank.lemma5_schur_correction_pr4,
    `LowCharRank.lemma6_rank_decay_f16,
    `LowCharRank.matAdd_zero_left,
    `LowCharRank.matAdd_zero_right,
    `LowCharRank.matMul_neg_left,
    `LowCharRank.matMul_neg_right,
    `LowCharRank.matMul_zero_left,
    `LowCharRank.matMul_zero_right,
    `LowCharRank.matNeg,
    `LowCharRank.matSliceT4,
    `LowCharRank.matSlice_eq_xSlice,
    `LowCharRank.matSlice_eq_ySlice,
    `LowCharRank.order4_f16_wf_induction,
    `LowCharRank.poly_minor_excess_bound,
    `LowCharRank.proj_poly_minor_excess_bound,
    `LowCharRank.quarticBudget,
    `LowCharRank.quarticBudget_114_optimal,
    `LowCharRank.quarticBudget_exact_margin,
    `LowCharRank.schurCorrectionTerms,
    `LowCharRank.schurCorrectionTerms_length,
    `LowCharRank.schur_uv_exact,
    `LowCharRank.seven_step_cost_f16,
    `LowCharRank.seven_step_cost_telescoping_f16,
    `LowCharRank.seven_step_decay_f16,
    `LowCharRank.splitBudget,
    `LowCharRank.sumPR4Terms,
    `LowCharRank.sumPR4Terms_append,
    `LowCharRank.t4Add,
    `LowCharRank.t4Add_assoc,
    `LowCharRank.t4Add_comm,
    `LowCharRank.t4Add_zero,
    `LowCharRank.t4Neg,
    `LowCharRank.t4Sub,
    `LowCharRank.t4Sub_add_cancel,
    `LowCharRank.t4Zero,
    `LowCharRank.t4Zero_add,
    `LowCharRank.t4_eq_zero_of_full_zeroCount,
    `LowCharRank.truncMatInvNormalized,
    `LowCharRank.truncMatMul,
    `LowCharRank.truncMatMul_inv_normalized,
    `LowCharRank.truncMatSub,
    `LowCharRank.uniformization_shift_avg,
    `LowCharRank.uniformization_two_stage_nat,
    `LowCharRank.xSliceMat,
    `LowCharRank.ySliceMat,
    `LowCharRank.zeroCountT4,
    `LowCharRank.zeroCountT4_eq_sum_pow_nullity,
    `LowCharRank.zeroCountT4_le_total,
    `LowCharRank.analytic_rank_ext_f16_nat,
    `LowCharRank.appendVec,
    `LowCharRank.chiPullMat,
    `LowCharRank.descendPR4List,
    `LowCharRank.descendPR4List_length,
    `LowCharRank.descendPR4List_sound,
    `LowCharRank.descendPR4Term,
    `LowCharRank.descendPR4Term_length,
    `LowCharRank.descendPR4Term_sound,
    `LowCharRank.directSumPowT4,
    `LowCharRank.directSumT4,
    `LowCharRank.extF2ToF16,
    `LowCharRank.f16Basis,
    `LowCharRank.f16Chi,
    `LowCharRank.f16Chi_add,
    `LowCharRank.f16Coord,
    `LowCharRank.f16Coord0_f2ToF16,
    `LowCharRank.f16Coord0_mul_decomp,
    `LowCharRank.f16Coord_add,
    `LowCharRank.f16Coord_pack,
    `LowCharRank.f16EvalS,
    `LowCharRank.f16EvalS_add,
    `LowCharRank.f16LagrangeWeight,
    `LowCharRank.f16Out,
    `LowCharRank.f16Phi,
    `LowCharRank.f16Phi_add,
    `LowCharRank.f16Psi,
    `LowCharRank.f16Psi_add,
    `LowCharRank.f16ScaleF2,
    `LowCharRank.f16Triple_rank24_exact,
    `LowCharRank.f4Bit0,
    `LowCharRank.f4Bit1,
    `LowCharRank.f4Chi,
    `LowCharRank.f4Chi_add,
    `LowCharRank.f4Out,
    `LowCharRank.f4Phi,
    `LowCharRank.f4Phi_add,
    `LowCharRank.f4Psi,
    `LowCharRank.f4Psi_add,
    `LowCharRank.f4ScaleF2,
    `LowCharRank.f4Triple_rank6_exact,
    `LowCharRank.isZeroVec_f16_iff_lambda,
    `LowCharRank.lamPullMat,
    `LowCharRank.lambdaExtT4,
    `LowCharRank.lambdaExtT4_eq_pullback_directSum24,
    `LowCharRank.matVecMul_directSumT4,
    `LowCharRank.matVecMul_lambdaExtT4,
    `LowCharRank.order4_f2_descent_closure,
    `LowCharRank.order4_f2_pr_le_2736_ar_nat,
    `LowCharRank.packF16,
    `LowCharRank.packF16Vec,
    `LowCharRank.packF16_unpack,
    `LowCharRank.pack_unpack_vec,
    `LowCharRank.phiPullMat,
    `LowCharRank.pr4_descent_f16_to_f2,
    `LowCharRank.psiPullMat,
    `LowCharRank.pullbackW,
    `LowCharRank.pullbackX,
    `LowCharRank.pullbackY,
    `LowCharRank.pullbackZ,
    `LowCharRank.sumVec_add_dim,
    `LowCharRank.sumVec_cast,
    `LowCharRank.sumVec_f2_mul4_eq_f16,
    `LowCharRank.unpackF16Vec,
    `LowCharRank.unpack_pack_vec,
    `LowCharRank.zeroCountT4_directSum,
    `LowCharRank.zeroCountT4_directSumPow,
    `LowCharRank.zeroCountT4_eq_xSlice_sum,
    `LowCharRank.zeroCountT4_eq_ySlice_sum,
    `LowCharRank.zeroCountT4_lambdaExt_eq_ext,
    `LowCharRank.zeroCountT4_pullback4,
    `LowCharRank.zeroCountT4_pullbackW,
    `LowCharRank.zeroCountT4_pullbackX,
    `LowCharRank.zeroCountT4_pullbackY,
    `LowCharRank.zeroCountT4_pullbackZ,
    `LowCharRank.HasTZDeg,
    `LowCharRank.Phase16,
    `LowCharRank.Phase8,
    `LowCharRank.Phase9,
    `LowCharRank.albert_image_containment_rank_le,
    `LowCharRank.albert_span_implies_ker_sub,
    `LowCharRank.binLinComb,
    `LowCharRank.binLinComb_linear,
    `LowCharRank.binary_telescoping,
    `LowCharRank.cauchy_schwarz_nat,
    `LowCharRank.cubic_rank_budget_nat,
    `LowCharRank.delta3_f2_values_04,
    `LowCharRank.deltaPhase,
    `LowCharRank.deltaPhase_add,
    `LowCharRank.deltaPhase_cocycle,
    `LowCharRank.deltaPhase_comm,
    `LowCharRank.deltaPhase_const,
    `LowCharRank.deltaPhase_f2_self_twice,
    `LowCharRank.deltaPhase_f3_self_thrice,
    `LowCharRank.deltaPhase_iotaMulF2_one,
    `LowCharRank.deltaPhase_iotaMulF2_zero,
    `LowCharRank.deltaPhase_mulNat,
    `LowCharRank.deltaPhase_neg,
    `LowCharRank.deltaPhase_sub,
    `LowCharRank.deltaPhase_zero_dir,
    `LowCharRank.finAdd,
    `LowCharRank.finAdd_assoc,
    `LowCharRank.finAdd_comm,
    `LowCharRank.finAdd_eq_zero_iff,
    `LowCharRank.finAdd_left_comm,
    `LowCharRank.finAdd_neg_self,
    `LowCharRank.finAdd_sub_cancel,
    `LowCharRank.finAdd_zero,
    `LowCharRank.finMulNat,
    `LowCharRank.finMulNat_add,
    `LowCharRank.finMulNat_mod_zero,
    `LowCharRank.finMulNat_mul,
    `LowCharRank.finMulNat_neg,
    `LowCharRank.finMulNat_one,
    `LowCharRank.finMulNat_sub,
    `LowCharRank.finMulNat_succ,
    `LowCharRank.finMulNat_two,
    `LowCharRank.finMulNat_zero,
    `LowCharRank.finNeg,
    `LowCharRank.finNeg_add,
    `LowCharRank.finNeg_add_self,
    `LowCharRank.finNeg_eq_zero_iff,
    `LowCharRank.finNeg_neg,
    `LowCharRank.finNeg_zero,
    `LowCharRank.finSub,
    `LowCharRank.finSub_add_cancel,
    `LowCharRank.finSub_eq_zero_iff,
    `LowCharRank.finSub_self,
    `LowCharRank.finSub_zero,
    `LowCharRank.finZero,
    `LowCharRank.finZero.congr_simp,
    `LowCharRank.finZero_add,
    `LowCharRank.hasTZDeg_add,
    `LowCharRank.hasTZDeg_comp_linear,
    `LowCharRank.hasTZDeg_const,
    `LowCharRank.hasTZDeg_f2_mul2_drop,
    `LowCharRank.hasTZDeg_f2_pow2_delta_zero,
    `LowCharRank.hasTZDeg_iotaMulF2,
    `LowCharRank.hasTZDeg_iotaMul_phase16,
    `LowCharRank.hasTZDeg_iotaMul_phase8,
    `LowCharRank.hasTZDeg_mono,
    `LowCharRank.hasTZDeg_mulNat,
    `LowCharRank.hasTZDeg_neg,
    `LowCharRank.hasTZDeg_shift,
    `LowCharRank.hasTZDeg_sub,
    `LowCharRank.iotaMulF2,
    `LowCharRank.nonclassical_cubic_f2_atom_le_tau,
    `LowCharRank.nonclassical_cubic_f2_decomp,
    `LowCharRank.partialLift,
    `LowCharRank.partialLift_linear,
    `LowCharRank.sharp_bias_to_ar_d3_nat,
    `LowCharRank.sharp_bias_to_ar_d4_nat,
    `LowCharRank.sumFinMod,
    `LowCharRank.sumFinMod_add,
    `LowCharRank.sumFinMod_congr,
    `LowCharRank.ternary_one_atom_elimination,
    `LowCharRank.topDeriv3F2,
    `LowCharRank.topDeriv3F2_diag_sym,
    `LowCharRank.topDeriv3F3,
    `LowCharRank.topDeriv4F2,
    `LowCharRank.topDeriv4F2_diag_integrability,
    `LowCharRank.HasBilinearPolar,
    `LowCharRank.LinIndepOn,
    `LowCharRank.deltaF2,
    `LowCharRank.diag_functional_linear_f2,
    `LowCharRank.equivariant_codim_budget,
    `LowCharRank.evalPair12,
    `LowCharRank.evalPair13,
    `LowCharRank.evalPair14,
    `LowCharRank.grand_thm_B3_cleared_ar_nat,
    `LowCharRank.grand_thm_B3_cleared_bias_nat,
    `LowCharRank.halfLift,
    `LowCharRank.hamWeight,
    `LowCharRank.hasTZDeg3_fourteen_S1,
    `LowCharRank.hasTZDeg3_two_hamWeight,
    `LowCharRank.hasTZDeg3_two_iota_linear,
    `LowCharRank.iotaF2,
    `LowCharRank.isotropic_subspace_rank_bound,
    `LowCharRank.lemma7_amortized_codim,
    `LowCharRank.lemma7_kernel_vanishing,
    `LowCharRank.lemma7_transposition_kernel_vanishing,
    `LowCharRank.lemma8_divided_square_primitive,
    `LowCharRank.offdiag_product_rule_phase16,
    `LowCharRank.pf2,
    `LowCharRank.quarterLift,
    `LowCharRank.quartic_rank_bounds_nat,
    `LowCharRank.quartic_strength_bias_chained_nat,
    `LowCharRank.quartic_telescoping_phase16,
    `LowCharRank.s2PolarMat,
    `LowCharRank.s2PolarMat_rank_even,
    `LowCharRank.s2PolarMat_rank_ge,
    `LowCharRank.s2PolarMat_sq_id_even,
    `LowCharRank.s4BitExtract,
    `LowCharRank.s4_classical_strength_lower_bound,
    `LowCharRank.s4_exact_nonclassical_rank_one,
    `LowCharRank.s4_nonclassical_decomp_exact,
    `LowCharRank.s4_nonclassical_rank_le_one,
    `LowCharRank.s4_not_tzDeg3_of_ge4,
    `LowCharRank.s4_single_factor_extract,
    `LowCharRank.s4_two_gen_equivariance,
    `LowCharRank.s4_zero_of_lt4,
    `LowCharRank.single_bit_quarter_collapse,
    `LowCharRank.symPair,
    `LowCharRank.symS1,
    `LowCharRank.symS2,
    `LowCharRank.symS4,
    `LowCharRank.sym_pairing_diag_eval_f2,
    `LowCharRank.twoHamWeight
  ]
  let mut listedSet : Std.HashSet Name := {}
  for nm in listedPublic do
    if listedSet.contains nm then
      throwError s!"Duplicate declaration in listedPublic: {nm}"
    listedSet := listedSet.insert nm
  let mut total := 0
  let mut thmCount := 0
  let mut defCount := 0
  let mut envPublic : Std.HashSet Name := {}
  let mut bad : List (Name × List Name) := []
  let mut axUsed : Std.HashSet Name := {}
  let modNames := env.header.moduleNames
  for (name, cinfo) in env.constants.map₁.toList do
    if let some modIdx := env.getModuleIdxFor? name then
      let modName := modNames[modIdx.toNat]!
      if modName == `LowCharRank || (`LowCharRank).isPrefixOf modName then
        total := total + 1
        let axs := (← Lean.collectAxioms name).toList
        for a in axs do axUsed := axUsed.insert a
        let extra := axs.filter (fun a => !(allowed.contains a))
        if !extra.isEmpty then
          bad := (name, extra) :: bad
        if !isAux name then
          envPublic := envPublic.insert name
          match cinfo with
          | .thmInfo _ => thmCount := thmCount + 1
          | _ => defCount := defCount + 1
  if !bad.isEmpty then
    throwError s!"Disallowed axioms detected in {bad.length} declarations: {bad}"
  let missingFromList := envPublic.toList.filter (fun nm => !(listedSet.contains nm))
  let extraInList := listedPublic.filter (fun nm => !(envPublic.contains nm))
  if !missingFromList.isEmpty || !extraInList.isEmpty then
    throwError s!"Public declaration inventory mismatch: missing={missingFromList}, extra={extraInList}"
  let sortedAx := axUsed.toList.mergeSort (fun a b => a.toString < b.toString)
  IO.println s!"ENV_SWEEP_PASS: total_declarations={total}, public_listed={envPublic.size} ({thmCount} theorems, {defCount} defs/types), disallowed=0, axioms_used={sortedAx}"
