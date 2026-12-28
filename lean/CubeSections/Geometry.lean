-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Matrix Real
open scoped Matrix
namespace CubeSections
namespace Section
variable {N k : ℕ} (S : Section N k)

include S in
theorem k_pos : 0 < (k : ℝ) := by exact_mod_cast S.hk

theorem ρ_nonneg (i : Fin N) : 0 ≤ S.ρ i := by
  simp only [ρ, P, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem ρ_le_m (i : Fin N) : S.ρ i ≤ S.m :=
  Finset.le_sup' S.ρ (Finset.mem_univ i)

theorem sum_ρ : ∑ i, S.ρ i = (k : ℝ) := by
  change Matrix.trace (S.Aᵀ * S.A) = _
  rw [Matrix.trace_mul_comm, S.rows]
  simp

theorem m_pos : 0 < S.m := by
  by_contra! h
  have hn := S.sum_ρ
  have hp := S.k_pos
  have : ∑ i, S.ρ i ≤ 0 := Finset.sum_nonpos fun i _ => (S.ρ_le_m i).trans h
  linarith

theorem δ_pos : 0 < S.δ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (S.hk.trans S.hdim))) S.ρ
  have hi' : S.m = S.ρ i := hi
  have hp : 0 < S.ρ i := hi' ▸ S.m_pos
  exact Finset.sum_pos' (fun i _ => sq_nonneg (S.ρ i)) ⟨i, Finset.mem_univ i, by positivity⟩

theorem δ_le : S.δ ≤ S.m * k := by
  calc S.δ = ∑ i, S.ρ i * S.ρ i := by simp [δ, sq]
       _ ≤ ∑ i, S.m * S.ρ i := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (S.ρ_le_m i) (S.ρ_nonneg i)
       _ = S.m * k := by rw [← Finset.mul_sum, S.sum_ρ]

theorem cube_sum_le : ∑ i, S.ρ i ^ 3 ≤ S.m * S.δ := by
  rw [δ, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [pow_succ', sq]
    exact mul_le_mul_of_nonneg_right (S.ρ_le_m i) (mul_self_nonneg _)

theorem projection_sq : S.P * S.P = S.P := by
  rw [P, ← Matrix.mul_assoc, Matrix.mul_assoc S.Aᵀ S.A S.Aᵀ, S.rows, Matrix.mul_one]

theorem projection_symm : S.Pᵀ = S.P := by simp [P]

theorem embed_norm (x : E (N-k)) : ‖S.embed x‖ = ‖x‖ := S.coord.norm_map x

theorem continuous_embed : Continuous S.embed :=
  continuous_subtypeVal.comp S.coord.continuous

theorem compact : IsCompact S.K := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  constructor
  · refine (show IsClosed (cube N) from ?_).preimage S.continuous_embed
    simp only [cube, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · apply (Metric.isBounded_iff_subset_closedBall 0).mpr
    refine ⟨√(N:ℝ), ?_⟩
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, ← S.embed_norm x]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin N, (1:ℝ) := Finset.sum_le_sum fun i _ =>
        by nlinarith [abs_le.mp (show |S.embed x i| ≤ 1 from hx i)]
      _ = _ := by simp

theorem zero_interior : (0 : E (N-k)) ∈ interior S.K := by
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0:E (N-k)) zero_lt_one) ?_
  intro x hx i
  rw [Metric.mem_ball, dist_zero_right] at hx
  calc
    |S.embed x i| = ‖S.embed x i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖S.embed x‖ := PiLp.norm_apply_le _ _
    _ ≤ 1 := by rw [S.embed_norm]; exact hx.le

theorem vol_pos : 0 < S.vol := by
  have hp := isOpen_interior.measure_pos (μ := (volume : Measure (E (N-k))))
    (show (interior S.K).Nonempty from ⟨0, S.zero_interior⟩)
  exact ENNReal.toReal_pos (ne_of_gt (hp.trans_le (measure_mono interior_subset)))
    S.compact.measure_lt_top.ne

/-- Orthonormal coordinates exist for every permitted normal matrix. -/
theorem exists_for_matrix (hk : 0 < k) (hlt : k < N) (A : Matrix (Fin k) (Fin N) ℝ)
    (hA : A * Aᵀ = 1) : ∃ S : Section N k, S.A = A := by
  have hr : LinearMap.range A.toEuclideanLin = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun y => ⟨Aᵀ.toEuclideanLin y, ?_⟩
    change ((Matrix.toLpLin 2 2 A).comp (Matrix.toLpLin 2 2 Aᵀ)) y = y
    rw [← Matrix.toLpLin_mul, hA, Matrix.toLpLin_one, LinearMap.id_apply]
  have hd := A.toEuclideanLin.finrank_range_add_finrank_ker
  rw [hr, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hd
  have he : Module.finrank ℝ (LinearMap.ker A.toEuclideanLin) = N-k := by omega
  exact ⟨⟨hk, hlt, A, hA, ((stdOrthonormalBasis ℝ (LinearMap.ker A.toEuclideanLin)).reindex
    (finCongr he)).repr.symm⟩, rfl⟩

end Section
end CubeSections
