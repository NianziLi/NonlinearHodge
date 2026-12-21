import NonlinearBKNMorphism.Analysis.ChernLu.StabilizerKilling

/-!
# Quotient metrics from weighted Killing forms

A positive rescaling on the simple factors need only be specified on
the diagonal in orthogonal directions. Equivariance of the projections
and the orbit cocycle ensure that the projections preserve the
stabilizer. Compactness gives the required negative definite restriction.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Coupling.Global Coupling.Associated Semisimple NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology InnerProductSpace

attribute [local instance high] InnerProductSpace.complexToReal

universe u

section Restriction

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (p : E →L[ℝ] V) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x)
    (hn : ∀ a, p a = 0 → a ≠ 0 → B a a < 0)

include hn in
/-- Orthogonal representatives exist by nondegeneracy on the kernel. -/
theorem horizontal_rep (a : E) :
    ∃ x : E, p x = p a ∧ ∀ y, p y = 0 → B x y = 0 := by
  let S := LinearMap.ker p.toLinearMap
  let L := fun x : E => (B x).comp S.subtypeL
  let T : S →ₗ[ℝ] (S →L[ℝ] ℝ) := {
    toFun := fun v => L v
    map_add' := by intro v w; ext u; exact DFunLike.congr_fun (map_add B (v:E) (w:E)) (u:E)
    map_smul' := by intro r v; ext u; exact DFunLike.congr_fun (map_smul B r (v:E)) (u:E) }
  have hi : Function.Injective T := by
    intro v w h
    have h₀ : T (v-w) = 0 := by rw [map_sub,h,sub_self]
    have he : B ((v-w : S) : E) ((v-w : S) : E) = 0 := DFunLike.congr_fun h₀ (v-w)
    by_contra hv
    have hz : ((v-w : S) : E) ≠ 0 := fun h => (sub_ne_zero.mpr hv) (Subtype.ext h)
    exact (hn _ (v-w : S).property hz).ne he
  have hd : Module.finrank ℝ S = Module.finrank ℝ (S →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (S →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq]
    simp
  obtain ⟨b,hb⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi) (L a)
  refine ⟨a - b,by rw [map_sub,show p b = 0 from b.property,sub_zero],?_⟩
  intro y hy
  rw [map_sub B,sub_apply]
  exact sub_eq_zero.mpr (DFunLike.congr_fun hb (⟨y,hy⟩ : S)).symm

include hs hn in
theorem metric_of_diagonal
    (hd : ∀ x, (∀ y, p y = 0 → B x y = 0) → B x x = ‖p x‖ ^ 2)
    (x : E) (hx : ∀ y, p y = 0 → B x y = 0) (a : E) :
    B x a = ⟪p x,p a⟫_ℝ := by
  obtain ⟨y,hy,hh⟩ := horizontal_rep p B hn a
  have he : B x a = B x y :=
    sub_eq_zero.mp (by rw [← map_sub,hx _ (by rw [map_sub,hy,sub_self])])
  rw [he,← hy]
  have h := hd (x+y) (by intro z hz; rw [map_add B,add_apply,hx z hz,hh z hz,zero_add])
  rw [map_add B,add_apply,map_add,map_add,map_add p,hd x hx,hd y hh,hs y x,
    norm_add_sq_real] at h
  linarith

end Restriction

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]

namespace Semisimple

omit [FiniteDimensional ℝ E] in
theorem centroid {A : E →L[ℝ] E}
    (he : ∀ g : G, ∀ x : E, A (adjoint E g x) = adjoint E g (A x)) (x y : E) :
    commutator G x (A y) = A (commutator G x y) := by
  have h : (fun g : G => adjoint E g (A y)) = A ∘ (fun g : G => adjoint E g y) :=
    funext fun g => (he g y).symm
  have hm := mfderiv_comp 1 (f := fun g : G => adjoint E g y) (g := A)
    (A.differentiable.mdifferentiable _)
    ((smooth_adjoint_apply (K := G) y).mdifferentiable (by simp) 1)
  rw [← h,mfderiv_eq_fderiv,A.fderiv] at hm
  exact DFunLike.congr_fun hm x

theorem centroid_swap {A : E →L[ℝ] E}
    (he : ∀ g : G, ∀ x : E, A (adjoint E g x) = adjoint E g (A x)) (x y : E) :
    commutator G (A x) y = commutator G x (A y) := by
  rw [commutator_swap (A x),centroid he,centroid he,commutator_swap y x,map_neg,neg_neg]

end Semisimple

namespace HomogeneousOrbit

variable {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η) (hG : GroupSemisimple G E)
    (hk : IsCompact (P.isotropy : Set G))

local instance : FiniteDimensional ℝ Y.model := Module.Finite.trans (R := ℝ) ℂ Y.model

include hd hG in
theorem centroid_vertical {A : E →L[ℝ] E}
    (he : ∀ g : G, ∀ x : E, A (adjoint E g x) = adjoint E g (A x))
    {a : E} (ha : P.projection hη a = 0) : P.projection hη (A a) = 0 := by
  let p := P.projection hη
  have hv (x y : E) : ⟪Complex.I • p x,p y⟫_ℝ =
      P.functional hG hη.1 hd (commutator G x y) :=
    (P.projection_form hη x y).trans (P.on_bracket hG hη.1 hd x y).symm
  obtain ⟨b,hb⟩ := P.projection_surjective hη (Complex.I • p (A a))
  change p b = Complex.I • p (A a) at hb
  have h : ⟪Complex.I • p (A a),Complex.I • p (A a)⟫_ℝ = 0 := by
    have hh := hv (A a) b
    rw [centroid_swap he,← hv,hb,show p a = 0 from ha,smul_zero,inner_zero_left] at hh
    exact hh
  exact (smul_eq_zero.mp (inner_self_eq_zero.mp h)).resolve_left Complex.I_ne_zero

end HomogeneousOrbit

/-- The projections onto factors sum to the identity. The proof
allows any such equivariant resolution with positive weights. -/
structure KillingWeights (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    (ι : Type*) [Fintype ι] where
  component : ι → E →L[ℝ] E
  total : ∀ a, ∑ i, component i a = a
  equivariant : ∀ i, ∀ g : G, ∀ a, component i (adjoint E g a) = adjoint E g (component i a)
  scale : ι → ℝ
  positive : ∀ i, 0 < scale i

namespace KillingWeights

variable {ι : Type*} [Fintype ι] (W : KillingWeights G E ι)

def form : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, W.scale i • (((ContinuousLinearMap.compL ℝ E E ℝ).flip (W.component i)).comp
    ((killing G E).comp (W.component i)))

theorem formula (a b : E) :
    W.form a b = ∑ i, W.scale i * killing G E (W.component i a) (W.component i b) := by
  simp only [form,_root_.sum_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.compL_apply,smul_eq_mul]

theorem symmetric (a b : E) : W.form a b = W.form b a := by
  rw [W.formula,W.formula]
  exact Finset.sum_congr rfl fun i _ => congrArg (W.scale i * ·) (killing_symmetric _ _)

theorem invariant (g : G) (a b : E) :
    W.form (adjoint E g a) (adjoint E g b) = W.form a b := by
  rw [W.formula,W.formula]
  simp only [W.equivariant,killing_invariant]

variable {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η) (hG : GroupSemisimple G E)
    (hk : IsCompact (P.isotropy : Set G))

include hd hG hk in
theorem negative (a : E) (ha : P.projection hη a = 0) (h₀ : a ≠ 0) :
    W.form a a < 0 := by
  have hn (i : ι) (hi : W.component i a ≠ 0) :
      W.scale i * killing G E (W.component i a) (W.component i a) < 0 := by
    have hh := P.centroid_vertical hη hd hG (W.equivariant i) ha
    have hv : D E Y.model P.π 1 (W.component i a) = 0 :=
      (unitary η hη (P.π 1)).injective (hh.trans (map_zero _).symm)
    exact mul_neg_of_pos_of_neg (W.positive i) (P.killing_negative hG hk _ hv hi)
  rw [W.formula,← neg_pos,← Finset.sum_neg_distrib]
  refine Finset.sum_pos' ?_ ?_
  · intro i _
    by_cases hi : W.component i a = 0
    · simp [hi]
    exact (neg_pos.mpr (hn i hi)).le
  · have hv : ∃ i, W.component i a ≠ 0 := by
      by_contra! h
      exact h₀ ((W.total a).symm.trans (Finset.sum_eq_zero fun i _ => h i))
    obtain ⟨i,hi⟩ := hv
    exact ⟨i,Finset.mem_univ _,neg_pos.mpr (hn i hi)⟩

/-- On directions orthogonal to the stabilizer the given metric
is the weighted sum of the Killing forms of the factors. -/
def Induces : Prop :=
  ∀ a : E, (∀ b, D E Y.model P.π 1 b = 0 → W.form a b = 0) →
    W.form a a = ‖unitary η hη (P.π 1) (D E Y.model P.π 1 a)‖ ^ 2

def metric (hd : Subfibrations.ClosedTwo η) (hG : GroupSemisimple G E)
    (hk : IsCompact (P.isotropy : Set G)) (h : W.Induces P hη) :
    OrbitMetric G (P.projection hη) where
  B := W.form
  symmetric := W.symmetric
  invariant := W.invariant
  negative := W.negative P hη hd hG hk
  induced := metric_of_diagonal _ _ W.symmetric (W.negative P hη hd hG hk)
    (fun a ha => h a (fun b hb => ha b (by
      change unitary η hη (P.π 1) (D E Y.model P.π 1 b) = 0
      rw [hb,map_zero])))

end KillingWeights
end NonlinearBKNMorphism.ChernLu.Normal
