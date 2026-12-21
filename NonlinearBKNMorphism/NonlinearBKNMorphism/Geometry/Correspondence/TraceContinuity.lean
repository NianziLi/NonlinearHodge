import NonlinearBKNMorphism.Geometry.Correspondence.FactorDegree
import Mathlib.Topology.Instances.Matrix

/-!
# Continuous contractions in a varying metric

A pointwise orthonormal frame need not be continuous. We compute its trace
in any local real basis, using the inverse Gram matrix. The same matrix
calculation gives the continuity of the pairing of two projected vectors
when the subspace is the image of a split surjection. No topology on the
ambient family of Hilbert spaces is needed.
-/

noncomputable section

open Matrix Topology Filter
namespace NonlinearBKNMorphism.Graphs.LocalMetric

section Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Type*} [AddCommGroup T] [Module ℝ T]
    (g : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (b : Module.Basis ι ℝ T)

/-- Matrix of the metric in an arbitrary real basis. -/
def gram : Matrix ι ι ℝ := Matrix.of fun i j => g (b i) (b j)

omit [DecidableEq ι] in
theorem gram_mul (c : ι → ℝ) (i : ι) :
    (gram g b *ᵥ c) i = g (b i) (b.equivFun.symm c) := by
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

variable (pos : ∀ v, v ≠ 0 → 0 < g v v)

include pos in
theorem gram_unit : IsUnit (gram g b).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro c d h
  apply b.equivFun.symm.injective
  apply sub_eq_zero.mp
  let v := b.equivFun.symm c - b.equivFun.symm d
  have hv (i : ι) : g (b i) v = 0 := by
    rw [show v = _ from rfl, map_sub, ← gram_mul, ← gram_mul, h, sub_self]
  have hz : g.flip v = 0 := b.ext hv
  by_contra hn
  have he : g v v = 0 := LinearMap.congr_fun hz v
  exact (pos v hn).ne' he

include pos in
theorem expansion (v : T) :
    ∑ i, (∑ k, (gram g b)⁻¹ i k * g (b k) v) • b i = v := by
  have eq : (fun k => g (b k) v) = gram g b *ᵥ b.equivFun v := by
    funext k
    rw [gram_mul, LinearEquiv.symm_apply_apply]
  change ∑ i, ((gram g b)⁻¹ *ᵥ (fun k => g (b k) v)) i • b i = v
  rw [eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (gram_unit g b pos),
    Matrix.one_mulVec, ← b.equivFun_symm_apply, LinearEquiv.symm_apply_apply]

include pos in
/-- A real resolution of the identity computes the same trace as any
basis contracted against the inverse Gram matrix. -/
theorem trace_eq {κ : Type*} [Fintype κ] (u : κ → T)
    (hu : ∀ v, ∑ j, g v (u j) • u j = v) (A : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) :
    ∑ j, A (u j) (u j) = ∑ i, ∑ k, (gram g b)⁻¹ i k * A (b i) (b k) := by
  calc
    _ = ∑ j, ∑ i, ∑ k, (gram g b)⁻¹ i k * (g (b k) (u j) * A (b i) (u j)) := by
      apply Finset.sum_congr rfl
      intro j _
      have e := congrArg (fun z => A z (u j)) (expansion g b pos (u j))
      simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, Finset.sum_mul, mul_assoc] using e.symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.mul_sum]
      have e := congrArg (A (b i)) (hu (b k))
      simp only [map_sum, map_smul, smul_eq_mul] at e
      rw [e]

include pos in
theorem pairing_eq (v : T) (L : T →ₗ[ℝ] ℝ) :
    L v = ∑ i, ∑ k, (gram g b)⁻¹ i k * g (b k) v * L (b i) := by
  have e := congrArg L (expansion g b pos v)
  simpa only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul] using e.symm

end Gram

section Continuous

variable {X : Type*} [TopologicalSpace X] {x : X} {ι : Type*} [Fintype ι]

theorem continuousAt_sum {f : ι → X → ℝ} (hf : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i, f i y) x :=
  tendsto_finsetSum _ fun i _ => hf i

variable [DecidableEq ι] {T : X → Type*} [∀ y, AddCommGroup (T y)] [∀ y, Module ℝ (T y)]
    (g : (y : X) → T y →ₗ[ℝ] T y →ₗ[ℝ] ℝ)
    (b : (y : X) → Module.Basis ι ℝ (T y))
    (pos : ∀ y v, v ≠ 0 → 0 < g y v v)
    (cg : ∀ i j, ContinuousAt (fun y => g y (b y i) (b y j)) x)

include pos cg in
theorem continuousAt_inverse (i j : ι) :
    ContinuousAt (fun y => (gram (g y) (b y))⁻¹ i j) x := by
  let G := fun y => gram (g y) (b y)
  have h : ContinuousAt G x := continuousAt_pi.mpr fun a =>
    continuousAt_pi.mpr fun c => cg a c
  have hi : ContinuousAt (fun y => (G y)⁻¹) x := by
    apply ContinuousAt.comp (continuousAt_matrix_inv (G x) _) h
    simp only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (gram_unit _ _ (pos x)).ne_zero
  exact continuousAt_pi.mp (continuousAt_pi.mp hi i) j

include pos cg in
theorem continuousAt_trace {κ : Type*} [Fintype κ] (u : (y : X) → κ → T y)
    (hu : ∀ y v, ∑ j, g y v (u y j) • u y j = v)
    (A : (y : X) → T y →ₗ[ℝ] T y →ₗ[ℝ] ℝ)
    (hA : ∀ i j, ContinuousAt (fun y => A y (b y i) (b y j)) x) :
    ContinuousAt (fun y => ∑ j, A y (u y j) (u y j)) x := by
  simp only [trace_eq _ (b _) (pos _) _ (hu _) _]
  exact continuousAt_sum fun i => continuousAt_sum fun j =>
    (continuousAt_inverse g b pos cg i j).mul (hA i j)

include pos cg in
theorem continuousAt_pairing (v : (y : X) → T y) (L : (y : X) → T y →ₗ[ℝ] ℝ)
    (hv : ∀ i, ContinuousAt (fun y => g y (b y i) (v y)) x)
    (hL : ∀ i, ContinuousAt (fun y => L y (b y i)) x) :
    ContinuousAt (fun y => L y (v y)) x := by
  conv =>
    arg 1
    ext y
    rw [pairing_eq (g y) (b y) (pos y) (v y) (L y)]
  exact continuousAt_sum fun i => continuousAt_sum fun j =>
    ((continuousAt_inverse g b pos cg i j).mul (hv j)).mul (hL i)

end Continuous


section Projection

variable {X : Type*} [TopologicalSpace X] {x : X}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : X → Type*} [∀ y, AddCommGroup (T y)] [∀ y, Module ℝ (T y)]
    {E : X → Type*} [∀ y, NormedAddCommGroup (E y)] [∀ y, InnerProductSpace ℂ (E y)]

def realDot (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  letI := InnerProductSpace.rclikeToReal ℂ V
  innerₗ V

theorem realDot_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (a b : V) :
    realDot V a b = (inner ℂ a b).re := rfl

/-- Extend the metric pulled back from the range of L by an auxiliary
positive metric on complementary directions. Orthogonal projection
then amounts to a nonsingular system on the whole parameter space. -/
theorem continuousAt_projection (b : (y : X) → Module.Basis ι ℝ (T y))
    (g : (y : X) → T y →ₗ[ℝ] T y →ₗ[ℝ] ℝ) (pos : ∀ y v, v ≠ 0 → 0 < g y v v)
    (H : (y : X) → T y →ₗ[ℝ] T y) (L : (y : X) → T y →ₗ[ℝ] E y)
    (S : (y : X) → Submodule ℂ (E y)) [∀ y, (S y).HasOrthogonalProjection]
    (ker : ∀ y v, L y v = 0 → H y v = 0 → v = 0)
    (mem : ∀ y v, L y v ∈ S y)
    (onto : ∀ y z, z ∈ S y → ∃ v, L y v = z ∧ H y v = 0)
    (ch : ∀ i j, ContinuousAt (fun y => g y (H y (b y i)) (H y (b y j))) x)
    (cl : ∀ i j, ContinuousAt (fun y => realDot _ (L y (b y i)) (L y (b y j))) x)
    (a c : (y : X) → E y)
    (ca : ∀ i, ContinuousAt (fun y => realDot _ (L y (b y i)) (a y)) x)
    (cc : ∀ i, ContinuousAt (fun y => realDot _ (L y (b y i)) (c y)) x) :
    ContinuousAt (fun y =>
      realDot _ ((S y).starProjection (a y)) ((S y).starProjection (c y))) x := by
  let G := fun y => (g y).compl₁₂ (H y) (H y) + (realDot _).compl₁₂ (L y) (L y)
  have hG (y : X) (v : T y) (hv : v ≠ 0) : 0 < G y v v := by
    change 0 < g y (H y v) (H y v) + realDot _ (L y v) (L y v)
    rw [realDot_apply, show (inner ℂ (L y v) (L y v)).re = ‖L y v‖ ^ 2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) _]
    by_cases z : H y v = 0
    · have h : L y v ≠ 0 := fun e => hv (ker y v e z)
      rw [z, map_zero, zero_add]
      exact pow_pos (norm_pos_iff.mpr h) _
    · exact add_pos_of_pos_of_nonneg (pos y _ z) (sq_nonneg _)
  have cG (i j : ι) : ContinuousAt (fun y => G y (b y i) (b y j)) x :=
    (ch i j).add (cl i j)
  choose v hv hz using fun y => onto y ((S y).starProjection (a y))
    ((S y).orthogonalProjectionOnto (a y)).property
  let f := fun y => ((realDot _).flip (c y)).comp (L y)
  have hc (i : ι) : ContinuousAt (fun y => G y (b y i) (v y)) x := by
    refine (ca i).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    change g y (H y (b y i)) (H y (v y)) + realDot _ (L y (b y i)) (L y (v y)) = _
    dsimp only
    rw [hz, map_zero, zero_add, hv, realDot_apply, realDot_apply,
      ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (mem y _)]
  refine (continuousAt_pairing G b hG cG v f hc cc).congr_of_eventuallyEq
    (Eventually.of_forall fun y => ?_)
  change _ = realDot _ (L y (v y)) (c y)
  dsimp only
  rw [hv, realDot_apply, realDot_apply, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr
      (show (S y).starProjection (a y) ∈ S y from ((S y).orthogonalProjectionOnto (a y)).property)]

end Projection

section Bundle

open Bundle

variable {X : Type*} [TopologicalSpace X] (D : Type*) [NormedAddCommGroup D]
    [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (T : X → Type*) [∀ y, AddCommGroup (T y)] [∀ y, Module ℝ (T y)]
    [∀ y, TopologicalSpace (T y)] [TopologicalSpace (TotalSpace D T)]
    [FiberBundle D T] [VectorBundle ℝ D T]

/-- Extend a local real frame arbitrarily outside its trivialization.
Only continuity at the specified point is used. -/
theorem exists_basis (x : X) :
    ∃ b : (y : X) → Module.Basis (Fin (Module.finrank ℝ D)) ℝ (T y),
      ∀ i, ContinuousAt (fun y => (⟨y, b y i⟩ : TotalSpace D T)) x := by
  classical
  let e := trivializationAt D T x
  let u := Module.finBasis ℝ D
  let b := fun (y : X) => if h : y ∈ e.baseSet then
      u.map (e.linearEquivAt ℝ y h).symm
    else u.map ((trivializationAt D T y).linearEquivAt ℝ y
      (FiberBundle.mem_baseSet_trivializationAt D T y)).symm
  refine ⟨b, fun i => ?_⟩
  rw [FiberBundle.continuousAt_section]
  refine (continuousAt_const (y := u i)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds
    (show x ∈ e.baseSet from FiberBundle.mem_baseSet_trivializationAt D T x)] with y hy
  change (e ⟨y, b y i⟩).2 = u i
  simp only [b, dite_eq_left hy, Module.Basis.map_apply, Trivialization.linearEquivAt_symm_apply,
    e.apply_mk_symm hy]

end Bundle

end NonlinearBKNMorphism.Graphs.LocalMetric
end
