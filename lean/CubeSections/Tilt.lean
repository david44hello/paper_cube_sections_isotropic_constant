-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
@[expose] public section
noncomputable section
namespace CubeSections.Tilt

open Filter MeasureTheory Matrix Set Real
open scoped Topology Matrix

/-! The repeated identity blocks in the positive-time part of Theorem 1.7.
The extra coordinates have copy index first and row index second. -/

variable {N k q : ℕ} {s : ℝ}

def old (q k : ℕ) (i : Fin N) : Fin (N + q*k) :=
  finSumFinEquiv (Sum.inl i)

def extra (N : ℕ) (a : Fin q) (j : Fin k) : Fin (N + q*k) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (a, j)))

def append {α : Type*} (f : Fin N → α) (g : Fin q → Fin k → α)
    (i : Fin (N + q*k)) : α :=
  Sum.elim f (fun t => Function.uncurry g (finProdFinEquiv.symm t)) (finSumFinEquiv.symm i)

@[simp] theorem append_old {α : Type*} (f : Fin N → α) (g : Fin q → Fin k → α)
    (i : Fin N) : append f g (old q k i) = f i := by simp [append, old]

@[simp] theorem append_extra {α : Type*} (f : Fin N → α) (g : Fin q → Fin k → α)
    (a : Fin q) (j : Fin k) : append f g (extra N a j) = g a j := by
  simp only [append, extra, Equiv.symm_apply_apply, Sum.elim_inr, Function.uncurry_apply_pair]

theorem all_coords {P : Fin (N + q*k) → Prop} (ho : ∀ i, P (old q k i))
    (he : ∀ a j, P (extra N a j)) (i : Fin (N + q*k)) : P i := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i | i
  · exact ho i
  · obtain ⟨⟨a,j⟩, rfl⟩ := finProdFinEquiv.surjective i
    exact he a j

theorem sum_split {α : Type*} [AddCommMonoid α] (f : Fin (N + q*k) → α) :
    ∑ i, f i = (∑ i : Fin N, f (old q k i)) + ∑ a : Fin q, ∑ j : Fin k, f (extra N a j) := by
  rw [← finSumFinEquiv.sum_comp f, Fintype.sum_sum_type,
    ← finProdFinEquiv.sum_comp (fun i : Fin (q*k) => f (finSumFinEquiv (Sum.inr i))),
    Fintype.sum_prod_type]
  rfl

variable (S : Section N k)

/-- For q > 0 and s ≥ 0, the rows after adjoining the copies have common
length √(1+3s). The formula divides every entry by that quantity. -/
def matrix (s : ℝ) (q : ℕ) : Matrix (Fin k) (Fin (N + q*k)) ℝ :=
  Matrix.of fun r i => append (S.A r)
    (fun (_ : Fin q) (j : Fin k) => if r = j then √(3*s/q) else 0) i / √(1+3*s)

@[simp] theorem matrix_old (s : ℝ) (q : ℕ) (r : Fin k) (i : Fin N) :
    matrix S s q r (old q k i) = S.A r i / √(1+3*s) := by simp [matrix]

@[simp] theorem matrix_extra (s : ℝ) (r : Fin k) (a : Fin q) (j : Fin k) :
    matrix S s q r (extra N a j) = (if r = j then √(3*s/q) else 0) / √(1+3*s) := by
  simp [matrix]

theorem rows (hs : 0 ≤ s) (hq : 0 < q) :
    matrix S s q * (matrix S s q)ᵀ = 1 := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < 1 + 3*s := by positivity
  ext r t
  have hA : ∑ i, S.A r i * S.A t i = (1 : Matrix (Fin k) (Fin k) ℝ) r t := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun S.rows r) t
  rw [Matrix.mul_apply, sum_split]
  simp only [Matrix.transpose_apply, matrix_old, matrix_extra, div_mul_div_comm,
    Real.mul_self_sqrt hd.le, ← Finset.sum_div, hA]
  by_cases h : r = t
  · subst t
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Real.mul_self_sqrt (show 0 ≤ 3*s/q by positivity)]
    simp
    field_simp
  · simp [h, ite_mul]

/-- At zero copies return the initial section. Only positive indices enter the limit. -/
def enlarged (hs : 0 ≤ s) (q : ℕ) : Section (N + q*k) k :=
  if h : q = 0 then by subst q; simpa using S
  else (Section.exists_for_matrix S.hk (S.hdim.trans_le (Nat.le_add_right N _))
    (matrix S s q) (rows S hs (Nat.pos_of_ne_zero h))).choose

theorem enlarged_A (hs : 0 ≤ s) (hq : 0 < q) : (enlarged S hs q).A = matrix S s q := by
  rw [enlarged, dite_eq_right hq.ne']
  exact (Section.exists_for_matrix S.hk (S.hdim.trans_le (Nat.le_add_right N _))
    (matrix S s q) (rows S hs hq)).choose_spec

theorem ρ_old (hs : 0 ≤ s) (hq : 0 < q) (i : Fin N) :
    (enlarged S hs q).ρ (old q k i) = S.ρ i / (1+3*s) := by
  simp only [Section.ρ, Section.P, enlarged_A S hs hq, Matrix.mul_apply, Matrix.transpose_apply,
    matrix_old, div_mul_div_comm, Real.mul_self_sqrt (show 0 ≤ 1+3*s by positivity),
    Finset.sum_div]

theorem ρ_extra (hs : 0 ≤ s) (a : Fin q) (j : Fin k) :
    (enlarged S hs q).ρ (extra N a j) = 3*s/q / (1+3*s) := by
  simp only [Section.ρ, Section.P, enlarged_A S hs (Fin.pos a), Matrix.mul_apply,
    Matrix.transpose_apply, matrix_extra, div_mul_div_comm,
    Real.mul_self_sqrt (show 0 ≤ 1+3*s by positivity), ← Finset.sum_div]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Real.mul_self_sqrt (show 0 ≤ 3*s/q by positivity)]

/-- Diagonal weights are squared Euclidean norms of columns. -/
theorem col_norm_sq (i : Fin N) :
    ‖S.A.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 = S.ρ i := by
  have he : S.A.toEuclideanLin (EuclideanSpace.single i 1) = WithLp.toLp 2 (S.Aᵀ i) := by
    change WithLp.toLp 2 (S.A *ᵥ Pi.single i 1) = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [he, EuclideanSpace.real_norm_sq_eq]
  simp [Section.ρ, Section.P, Matrix.mul_apply, sq]

theorem col_norm_old (hs : 0 ≤ s) (hq : 0 < q) (i : Fin N) :
    ‖(enlarged S hs q).A.toEuclideanLin (EuclideanSpace.single (old q k i) 1)‖ =
      ‖S.A.toEuclideanLin (EuclideanSpace.single i 1)‖ / √(1+3*s) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [col_norm_sq, ρ_old S hs hq, div_pow, col_norm_sq, Real.sq_sqrt (by positivity)]

theorem col_norm_extra (hs : 0 ≤ s) (a : Fin q) (j : Fin k) :
    ‖(enlarged S hs q).A.toEuclideanLin (EuclideanSpace.single (extra N a j) 1)‖ =
      √(3*s/q) / √(1+3*s) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [col_norm_sq, ρ_extra, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

theorem m_eq_max (hs : 0 ≤ s) (hq : 0 < q) :
    (enlarged S hs q).m = max (S.m / (1+3*s)) (3*s/q / (1+3*s)) := by
  have hd : 0 ≤ 1+3*s := by positivity
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (max_le ?_ ?_)
  · apply all_coords (P := fun j => (enlarged S hs q).ρ j ≤ _) _ _ i
    · intro j
      rw [ρ_old S hs hq]
      exact le_max_of_le_left (div_le_div_of_nonneg_right (S.ρ_le_m j) hd)
    · intro a j
      rw [ρ_extra]
      exact le_max_right _ _
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (S.hk.trans S.hdim))) S.ρ
    rw [show S.m = S.ρ i from hi, ← ρ_old S hs hq]
    exact Section.ρ_le_m _ _
  · rw [← ρ_extra S hs (⟨0,hq⟩ : Fin q) ⟨0,S.hk⟩]
    exact Section.ρ_le_m _ _

theorem δ_eq (hs : 0 ≤ s) (hq : 0 < q) :
    (enlarged S hs q).δ = (S.δ + 9*k*s^2/q) / (1+3*s)^2 := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [Section.δ, sum_split]
  simp only [ρ_old S hs hq, ρ_extra, div_pow, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Section.δ]
  field_simp
  ring

theorem eventually_m (hs : 0 ≤ s) :
    ∀ᶠ q : ℕ in atTop, (enlarged S hs q).m = S.m / (1+3*s) := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (3*s)).eventually (gt_mem_nhds S.m_pos)]
    with q hq hsmall
  rw [m_eq_max S hs hq, max_eq_left (div_le_div_of_nonneg_right hsmall.le (by positivity))]

theorem eventually_m_le (hs : 0 ≤ s) {m₀ : ℝ} (hm : S.m ≤ m₀) :
    ∀ᶠ q : ℕ in atTop, (enlarged S hs q).m ≤ m₀ := by
  filter_upwards [eventually_m S hs] with q he
  rw [he]
  exact (div_le_self S.m_pos.le (by linarith)).trans hm

/-- Exact power of the normalizing factor in the error. -/
theorem scale_rescale (hs : 0 ≤ s) (u : ℝ) :
    √(S.m / (1+3*s)) * (u / (1+3*s)^2) =
      √S.m * u / (1+3*s)^(5/2:ℝ) := by
  have hd : 0 < 1+3*s := by positivity
  rw [Real.sqrt_div S.m_pos.le, div_mul_div_comm, Real.sqrt_eq_rpow (1+3*s),
    show (5/2:ℝ) = 1/2 + (2:ℕ) by norm_num, Real.rpow_add hd, Real.rpow_natCast]

theorem eventually_scale (hs : 0 ≤ s) :
    ∀ᶠ q : ℕ in atTop, (enlarged S hs q).scale =
      √S.m * (S.δ + 9*k*s^2/q) / (1+3*s)^(5/2:ℝ) := by
  filter_upwards [eventually_gt_atTop 0, eventually_m S hs] with q hq hm
  rw [Section.scale, hm, δ_eq S hs hq, scale_rescale S hs]

theorem tendsto_scale (hs : 0 ≤ s) :
    Tendsto (fun q : ℕ => (enlarged S hs q).scale) atTop
      (𝓝 (S.scale / (1+3*s)^(5/2:ℝ))) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (9*(k:ℝ)*s^2)
  have hc := ((h.const_add S.δ).const_mul √S.m).div_const ((1+3*s)^(5/2:ℝ))
  rw [add_zero] at hc
  exact hc.congr' ((eventually_scale S hs).mono fun _ he => he.symm)

/-- Zero tests on the appended copies. -/
def extend (q k : ℕ) (p : Fin N → ℝ → ℝ) : Fin (N + q*k) → ℝ → ℝ :=
  append p (fun _ _ _ => 0)

variable (p : Fin N → ℝ → ℝ)

@[simp] theorem extend_old (q k : ℕ) (i : Fin N) :
    extend q k p (old q k i) = p i := append_old _ _ _

@[simp] theorem extend_extra (a : Fin q) (j : Fin k) :
    extend q k p (extra N a j) = fun _ => 0 := append_extra _ _ _ _

theorem zero_test : IsTest (fun _ => 0) := by
  refine ⟨contDiffOn_const, fun _ _ => rfl, ?_, ?_⟩ <;> simp [mean]

theorem extend_test (hp : ∀ i, IsTest (p i)) (q k : ℕ) :
    ∀ i, IsTest (extend q k p i) := by
  refine all_coords ?_ ?_
  · simpa only [extend_old] using hp
  · intro a j
    rw [extend_extra]
    exact zero_test

theorem size_nonneg (f : ℝ → ℝ) : 0 ≤ size f :=
  add_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _) (Real.iSup_nonneg fun _ => abs_nonneg _)

theorem size_zero : size (fun _ => 0) = 0 := by
  have : Nonempty (Icc (-1:ℝ) 1) := ⟨⟨0, by constructor <;> norm_num⟩⟩
  simp [size]

theorem extend_size (hN : 0 < N) (q k : ℕ) :
    (⨆ i, size (extend q k p i)) = ⨆ i, size (p i) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : Nonempty (Fin (N + q*k)) := Fin.pos_iff_nonempty.mp (by omega)
  apply le_antisymm
  · refine ciSup_le (all_coords ?_ ?_)
    · intro i
      rw [extend_old]
      exact le_ciSup (Set.finite_range (fun j => size (p j))).bddAbove i
    · intro a j
      rw [extend_extra, size_zero]
      exact Real.iSup_nonneg fun i => size_nonneg (p i)
  · refine ciSup_le fun i => ?_
    rw [← extend_old p q k i]
    exact le_ciSup (Set.finite_range (fun j => size (extend q k p j))).bddAbove (old q k i)

theorem extend_avg (T : Section (N + q*k) k) :
    (∑ i, T.avg (fun x => extend q k p i (x i))) =
      ∑ i, T.avg (fun x => p i (x (old q k i))) := by
  rw [sum_split]
  simp [Section.avg]

theorem extend_quartic (hs : 0 ≤ s) (hq : 0 < q) :
    9/8 * (∑ i, (enlarged S hs q).ρ i ^ 2 * mean (fun u => u^4 * extend q k p i u)) =
      9/(8*(1+3*s)^2) * ∑ i, S.ρ i^2 * mean (fun u => u^4 * p i u) := by
  rw [sum_split]
  simp only [extend_old, extend_extra, mul_zero, show mean (fun _ => 0) = 0 by simp [mean],
    Finset.sum_const_zero, add_zero, ρ_old S hs hq, div_pow, div_mul_eq_mul_div, ← Finset.sum_div]
  have hd : 0 < 1+3*s := by positivity
  field_simp

/-! The linear constraint used when slicing in the last coordinates. -/

def original (z : E (N + q*k)) : E N := WithLp.toLp 2 fun i => z (old q k i)

def copyVec (z : E (N + q*k)) (a : Fin q) : E k :=
  WithLp.toLp 2 fun j => z (extra N a j)

def join (x : E N) (y : Fin q → E k) : E (N + q*k) :=
  WithLp.toLp 2 (append x.ofLp fun a => (y a).ofLp)

@[simp] theorem original_join (x : E N) (y : Fin q → E k) :
    original (join x y) = x := by
  ext i
  exact append_old _ _ _

@[simp] theorem copyVec_join (x : E N) (y : Fin q → E k) :
    copyVec (join x y) = y := by
  ext a j
  exact append_extra _ _ _ _

@[simp] theorem join_coords (z : E (N + q*k)) : join (original z) (copyVec z) = z := by
  ext i
  refine all_coords (P := fun t => join (original z) (copyVec z) t = z t) ?_ ?_ i
  · exact fun j => append_old _ _ _
  · exact fun a j => append_extra _ _ _ _

theorem norm_sq (z : E (N + q*k)) :
    ‖z‖ ^ 2 = ‖original z‖ ^ 2 + ∑ a, ‖copyVec z a‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact sum_split _

theorem mem_cube_iff (z : E (N + q*k)) :
    z ∈ cube (N + q*k) ↔ original z ∈ cube N ∧ ∀ a, copyVec z a ∈ cube k :=
  ⟨fun h => ⟨fun i => h (old q k i), fun a j => h (extra N a j)⟩,
    fun h => all_coords h.1 h.2⟩

/-- The sum whose density is evaluated at the negative of the original image. -/
def noise (s : ℝ) (y : Fin q → E k) : E k :=
  WithLp.toLp 2 fun r => √(3*s/q) * ∑ a, y a r

theorem matrix_apply (s : ℝ) (z : E (N + q*k)) (r : Fin k) :
    (matrix S s q).toEuclideanLin z r =
      (S.A.toEuclideanLin (original z) r + noise s (copyVec z) r) / √(1+3*s) := by
  change (∑ i, matrix S s q r i * z i) =
    ((∑ i, S.A r i * z (old q k i)) + √(3*s/q) * ∑ a : Fin q, z (extra N a r)) / _
  rw [sum_split]
  simp only [matrix_old, matrix_extra, div_mul_eq_mul_div, ← Finset.sum_div, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, add_div]

theorem mem_ker_iff (hs : 0 ≤ s) (hq : 0 < q) (z : E (N + q*k)) :
    z ∈ LinearMap.ker (enlarged S hs q).A.toEuclideanLin ↔
      noise s (copyVec z) = -S.A.toEuclideanLin (original z) := by
  have hd : √(1+3*s) ≠ 0 := by positivity
  rw [enlarged_A S hs hq, LinearMap.mem_ker]
  constructor
  · intro h
    ext r
    have hr := congrArg (fun w : E k => w r) h
    change (matrix S s q).toEuclideanLin z r = 0 at hr
    rw [matrix_apply, div_eq_zero_iff, or_iff_left hd] at hr
    exact eq_neg_of_add_eq_zero_right hr
  · intro h
    ext r
    rw [matrix_apply, h]
    simp

theorem noise_embed (hs : 0 ≤ s) (hq : 0 < q) (v : E (N+q*k-k)) :
    noise s (copyVec ((enlarged S hs q).embed v)) =
      -S.A.toEuclideanLin (original ((enlarged S hs q).embed v)) :=
  (mem_ker_iff S hs hq _).mp ((enlarged S hs q).coord v).property

/-- The uniform estimate at zero, with the constant fixed before the dimensions. -/
def ZeroEstimate (m₀ C : ℝ) : Prop :=
  ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
    ∀ p : Fin N → ℝ → ℝ, (∀ i, IsTest (p i)) →
      |(∑ i, S.avg (fun x => p i (x i))) -
         9/8 * ∑ i, S.ρ i^2 * mean (fun u => u^4 * p i u)| ≤
        C * (⨆ i, size (p i)) * S.scale

/-- The only convergence needed is for one original coordinate at a time.
There is no uniformity requirement in the section, test or positive time. -/
def CoordLimit (hs : 0 ≤ s) (i : Fin N) (f : ℝ → ℝ) : Prop :=
  Tendsto (fun q : ℕ => (enlarged S hs q).avg (fun x => f (x (old q k i))))
    atTop (𝓝 (S.tilted s (fun x => f (x i))))

variable {m₀ C : ℝ}

/-- The finite-dimensional estimate expressed entirely in terms of the original
tests, apart from averaging them on the enlarged section. -/
theorem eventually_estimate (hzero : ZeroEstimate m₀ C) (hm : S.m ≤ m₀)
    (hp : ∀ i, IsTest (p i)) (hs : 0 ≤ s) :
    ∀ᶠ q : ℕ in atTop,
      |(∑ i, (enlarged S hs q).avg (fun x => p i (x (old q k i)))) -
        9/(8*(1+3*s)^2) * ∑ i, S.ρ i^2 * mean (fun u => u^4 * p i u)| ≤
        C * (⨆ i, size (p i)) * (enlarged S hs q).scale := by
  filter_upwards [eventually_gt_atTop 0, eventually_m_le S hs hm] with q hq hmq
  have h := hzero (enlarged S hs q) hmq (extend q k p) (extend_test p hp q k)
  rw [extend_avg, extend_quartic S p hs hq, extend_size p (S.hk.trans S.hdim)] at h
  exact h

theorem estimate_of_limit (hzero : ZeroEstimate m₀ C) (hm : S.m ≤ m₀)
    (hp : ∀ i, IsTest (p i)) (hs : 0 ≤ s) (hlim : ∀ i, CoordLimit S hs i (p i)) :
    |(∑ i, S.tilted s (fun x => p i (x i))) -
       9/(8*(1+3*s)^2) * ∑ i, S.ρ i^2 * mean (fun u => u^4 * p i u)| ≤
      C * (⨆ i, size (p i)) * S.scale / (1+3*s)^(5/2:ℝ) := by
  have hsum : Tendsto (fun q : ℕ =>
      ∑ i, (enlarged S hs q).avg (fun x => p i (x (old q k i)))) atTop
      (𝓝 (∑ i, S.tilted s (fun x => p i (x i)))) :=
    tendsto_finsetSum _ fun i _ => hlim i
  rw [mul_div_assoc]
  exact le_of_tendsto_of_tendsto (hsum.sub_const _).abs
    ((tendsto_scale S hs).const_mul _) (eventually_estimate S p hzero hm hp hs)

/-- Theorem 1.7 with the very same constant as at zero. -/
theorem marginal_of_zero (hzero : ∃ C, 0 ≤ C ∧ ZeroEstimate m₀ C)
    (hlim : ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
      ∀ {s : ℝ} (hs : 0 < s) (i : Fin N) (f : ℝ → ℝ), IsTest f → CoordLimit S hs.le i f) :
    Marginal m₀ := by
  obtain ⟨C, hC, hz⟩ := hzero
  refine ⟨C, hC, ?_⟩
  intro N k S hm p hp s hs
  rcases hs.eq_or_lt with he | hs
  · subst s
    simpa [Section.tilted] using hz S hm p hp
  · exact estimate_of_limit S p hz hm hp hs.le (fun i => hlim S hm hs i (p i) (hp i))

/-! Normalizing the densities. A scalar local limit and the slicing identity
suffice. The scalar normalizing constant need never be evaluated. -/

private theorem cube_compact (d : ℕ) : IsCompact (cube d) := by
  have he : cube d = WithLp.toLp 2 '' Icc (fun _ : Fin d => (-1:ℝ)) (fun _ => 1) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp, ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩, rfl⟩
    · rintro ⟨x,hx,rfl⟩ i
      exact abs_le.mpr ⟨hx.1 i, hx.2 i⟩
  rw [he]
  exact isCompact_Icc.image
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional

theorem mass_pos (s : ℝ) : 0 < ∫ x in cube N, S.weight s x := by
  have hK : cube N ∈ 𝓝 (0 : E N) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one) ?_
    intro x hx i
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact (show |x i| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x i).trans hx.le
  have : NeZero (volume (cube N)) := ⟨(volume.measure_pos_of_mem_nhds hK).ne'⟩
  have hw : Continuous (S.weight s) := by
    have hA := S.A.toEuclideanLin.continuous_of_finiteDimensional
    unfold Section.weight
    fun_prop
  exact integral_exp_pos (hw.continuousOn.integrableOn_compact (cube_compact N))

def prodDensity (g : ℝ → ℝ) (x : E N) : ℝ := ∏ r, g (-(S.A.toEuclideanLin x r))

theorem prodDensity_gaussian (c s : ℝ) (x : E N) :
    prodDensity S (fun t => c * exp (-t^2/(2*s))) x = c^k * S.weight s x := by
  simp only [prodDensity, neg_sq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    Section.weight, EuclideanSpace.real_norm_sq_eq]

variable {g : ℕ → ℝ → ℝ} {c : ℝ}

theorem tendsto_prodDensity (x : E N)
    (hl : ∀ t, Tendsto (fun q => g q t) atTop (𝓝 (c * exp (-t^2/(2*s))))) :
    Tendsto (fun q => prodDensity S (g q) x) atTop (𝓝 (c^k * S.weight s x)) := by
  rw [← prodDensity_gaussian]
  exact tendsto_finsetProd _ fun i _ => hl _

theorem prodDensity_bound {g : ℝ → ℝ} {B : ℝ} (hb : ∀ t, ‖g t‖ ≤ B) (x : E N) :
    ‖prodDensity S g x‖ ≤ B^k := by
  rw [prodDensity, norm_prod]
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun i : Fin k => ‖g (-(S.A.toEuclideanLin x i))‖) (g := fun _ => B)
    (fun _ _ => norm_nonneg _) (fun _ _ => hb _))

theorem tendsto_integral_prodDensity {F : E N → ℝ} (hF : IntegrableOn F (cube N))
    (hg : ∀ᶠ q in atTop, Measurable (g q)) {B : ℝ}
    (hb : ∀ᶠ q in atTop, ∀ t, ‖g q t‖ ≤ B)
    (hl : ∀ t, Tendsto (fun q => g q t) atTop (𝓝 (c * exp (-t^2/(2*s))))) :
    Tendsto (fun q => ∫ x in cube N, prodDensity S (g q) x * F x) atTop
      (𝓝 (c^k * ∫ x in cube N, S.weight s x * F x)) := by
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => B^k * ‖F x‖) ?_ ?_
    (hF.norm.const_mul _) ?_
  · filter_upwards [hg] with q hq
    have hA := S.A.toEuclideanLin.continuous_of_finiteDimensional
    have hm : Measurable (prodDensity S (g q)) := by
      apply Finset.measurable_prod
      intro i _
      exact hq.comp (show Continuous (fun x => -(S.A.toEuclideanLin x i)) by fun_prop).measurable
    exact hm.aestronglyMeasurable.mul hF.aestronglyMeasurable
  · filter_upwards [hb] with q hq
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (prodDensity_bound S hq x) (norm_nonneg _)
  · filter_upwards with x
    rw [← mul_assoc]
    exact (tendsto_prodDensity S x hl).mul_const _

theorem eventually_bound (hs : 0 < s)
    (hl : TendstoUniformly g (fun t => c * exp (-t^2/(2*s))) atTop) :
    ∀ᶠ q in atTop, ∀ t, ‖g q t‖ ≤ |c| + 1 := by
  filter_upwards [Metric.tendstoUniformly_iff.mp hl 1 zero_lt_one] with q hq t
  have h := hq t
  rw [dist_eq_norm] at h
  have he : exp (-t^2/(2*s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hc : ‖c * exp (-t^2/(2*s))‖ ≤ |c| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) he
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hc h.le)

/-- Law on the original cube obtained by slicing with a product of scalar densities. -/
def sliced (g : ℝ → ℝ) (F : E N → ℝ) : ℝ :=
  (∫ x in cube N, prodDensity S g x * F x) / (∫ x in cube N, prodDensity S g x)

/-- Cancel the constant Jacobian of a linear parametrization of the enlarged
kernel. Its value and sign do not enter the probability law. -/
theorem avg_eq_sliced (T : Section (N + q*k) k) {g : ℝ → ℝ} {J : ℝ} (F : E N → ℝ)
    (hF : (∫ z in T.K, F (original (T.embed z))) =
      J * ∫ x in cube N, prodDensity S g x * F x)
    (hvol : T.vol = J * ∫ x in cube N, prodDensity S g x) :
    T.avg (fun z => F (original z)) = sliced S g F := by
  have hJ : J ≠ 0 := by
    intro he
    rw [he, zero_mul] at hvol
    exact T.vol_pos.ne' hvol
  rw [Section.avg, hF, hvol, mul_div_mul_left _ _ hJ, sliced]

theorem tendsto_sliced_of_bound (hs : 0 < s) (hc : c ≠ 0)
    (hg : ∀ᶠ q in atTop, Measurable (g q)) {B : ℝ}
    (hb : ∀ᶠ q in atTop, ∀ t, ‖g q t‖ ≤ B)
    (hl : ∀ t, Tendsto (fun q => g q t) atTop (𝓝 (c * exp (-t^2/(2*s)))))
    {F : E N → ℝ} (hF : IntegrableOn F (cube N)) :
    Tendsto (fun q => sliced S (g q) F) atTop (𝓝 (S.tilted s F)) := by
  have h₁ : IntegrableOn (fun _ : E N => (1:ℝ)) (cube N) :=
    integrableOn_const (cube_compact N).measure_lt_top.ne
  have hden := tendsto_integral_prodDensity S h₁ hg hb hl
  simp only [mul_one] at hden
  have hc' := pow_ne_zero k hc
  have h := (tendsto_integral_prodDensity S hF hg hb hl).div hden
    (mul_ne_zero hc' (mass_pos S s).ne')
  rw [mul_div_mul_left _ _ hc'] at h
  rw [Section.tilted, ite_eq_right hs.ne']
  exact h

theorem tendsto_sliced (hs : 0 < s) (hc : c ≠ 0)
    (hg : ∀ᶠ q in atTop, Measurable (g q))
    (hl : TendstoUniformly g (fun t => c * exp (-t^2/(2*s))) atTop)
    {F : E N → ℝ} (hF : IntegrableOn F (cube N)) :
    Tendsto (fun q => sliced S (g q) F) atTop (𝓝 (S.tilted s F)) :=
  tendsto_sliced_of_bound S hs hc hg (eventually_bound hs hl) hl.tendsto_at hF

/-- Coordinate form of the last paragraph of Section 6. The slicing input
is needed only eventually, so small copy counts can be discarded. -/
theorem coordLimit_of_slicing (hs : 0 < s) (hc : c ≠ 0)
    (hg : ∀ᶠ q in atTop, Measurable (g q))
    (hl : TendstoUniformly g (fun t => c * exp (-t^2/(2*s))) atTop)
    (i : Fin N) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hslice : ∀ᶠ q : ℕ in atTop,
      (enlarged S hs.le q).avg (fun x => f (x (old q k i))) =
        sliced S (g q) (fun x => f (x i))) :
    CoordLimit S hs.le i f := by
  have hF : ContinuousOn (fun x : E N => f (x i)) (cube N) :=
    hf.comp (by fun_prop : ContinuousOn (fun x : E N => x i) (cube N))
      (fun _ hx => abs_le.mp (hx i))
  exact (tendsto_sliced S hs hc hg hl (hF.integrableOn_compact (cube_compact N))).congr'
    (hslice.mono fun _ he => he.symm)

/-- A version with separate inputs for slicing and the scalar local CLT.
The scalar functions may be renormalized by any nonzero factor depending on time. -/
theorem marginal_of_slicing (hzero : ∃ C, 0 ≤ C ∧ ZeroEstimate m₀ C)
    {d : ℝ → ℕ → ℝ → ℝ} {a : ℝ → ℝ}
    (ha : ∀ s, 0 < s → a s ≠ 0)
    (hd : ∀ s, 0 < s → ∀ᶠ q in atTop, Measurable (d s q))
    (hclt : ∀ s, 0 < s →
      TendstoUniformly (d s) (fun t => a s * exp (-t^2/(2*s))) atTop)
    (hslice : ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
      ∀ {s : ℝ} (hs : 0 < s) (i : Fin N) (f : ℝ → ℝ), IsTest f →
      ∀ᶠ q : ℕ in atTop, (enlarged S hs.le q).avg (fun x => f (x (old q k i))) =
        sliced S (d s q) (fun x => f (x i))) :
    Marginal m₀ := by
  refine marginal_of_zero hzero ?_
  intro N k S hm s hs i f hf
  exact coordLimit_of_slicing S hs (ha s hs) (hd s hs) (hclt s hs) i
    hf.1.continuousOn (hslice S hm hs i f hf)

end CubeSections.Tilt
