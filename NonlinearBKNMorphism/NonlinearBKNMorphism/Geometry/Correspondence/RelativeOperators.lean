import NonlinearBKNMorphism.Geometry.Correspondence.Subfibration
import NonlinearBKNMorphism.Cohomology.Transgression.LocalBeta

/-!
# Relative operators and the two frames of a sub-fibration

The four operators have types (1,0), (0,1), (1,0) and (0,1). When all
four carry the vertical tangent space into the relative tangent image,
their normal components descend through the projection. We construct
both expansion matrices of Theorem 1.11 from this condition, even if
the two frames have different cardinalities.
-/

noncomputable section
namespace NonlinearBKNMorphism.Frame
open MeasureTheory Coupling Transgression

variable {D B E : Type*} [AddCommGroup D] [Module ℂ D]
  [AddCommGroup B] [Module ℂ B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {n a : ℕ}

structure Operators (D E : Type*) [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  p : D →ₗ[ℂ] E
  q : D →ₗ⋆[ℂ] E
  t : D →ₗ[ℂ] E
  b : D →ₗ⋆[ℂ] E

namespace Operators

variable (o : Operators D E) (F : Submodule ℂ E) [F.HasOrthogonalProjection]
    (π : D →ₗ[ℂ] B)

def atVector (w : D) : Components E := ⟨o.p w, o.q w, o.t w, o.b w⟩

def projected : Operators D E where
  p := Fᗮ.starProjection.toLinearMap.comp o.p
  q := Fᗮ.starProjection.toLinearMap.comp o.q
  t := Fᗮ.starProjection.toLinearMap.comp o.t
  b := Fᗮ.starProjection.toLinearMap.comp o.b

theorem at_projected (w : D) :
    (o.projected F).atVector w = (o.atVector w).normal F := rfl

def Vertical : Prop :=
  ∀ w, π w = 0 → o.p w ∈ F ∧ o.q w ∈ F ∧ o.t w ∈ F ∧ o.b w ∈ F

theorem descends (h : o.Vertical F π) (v w : D) (e : π v = π w) :
    (o.projected F).atVector v = (o.projected F).atVector w := by
  have hz (u : E) (hu : u ∈ F) : Fᗮ.starProjection u = 0 := by
    rw [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply,
      (Submodule.starProjection_eq_self_iff.mpr hu), sub_self]
  obtain ⟨hp,hq,ht,hb⟩ := h (v - w) (by rw [map_sub, e, sub_self])
  have vanish : (o.projected F).p (v-w) = 0 ∧ (o.projected F).q (v-w) = 0 ∧
      (o.projected F).t (v-w) = 0 ∧ (o.projected F).b (v-w) = 0 :=
    ⟨hz _ hp, hz _ hq, hz _ ht, hz _ hb⟩
  simp only [map_sub, sub_eq_zero] at vanish
  simp only [atVector, vanish.1, vanish.2.1, vanish.2.2.1, vanish.2.2.2]

end Operators

variable {X : Type*} {M : X → Type*}
    [∀ x, NormedAddCommGroup (M x)] [∀ x, InnerProductSpace ℂ (M x)]
    (o : (x : X) → Operators D (M x)) (F : (x : X) → Submodule ℂ (M x))
    [∀ x, (F x).HasOrthogonalProjection] (p : X → D →ₗ[ℂ] B)
    (h : X → B →ₗ[ℂ] D) (f : X → Module.Basis (Fin n) ℂ D)
    (b : X → Module.Basis (Fin a) ℂ B)

def sampled (x : X) (i : Fin n) := (o x).atVector (f x i)

def relative (x : X) (r : Fin a) := ((o x).projected (F x)).atVector (h x (b x r))

private theorem expand_value (u : Operators D E) (v : D) (e : Fin n → D)
    (r : Fin n → ℂ) (he : u.atVector v = u.atVector (∑ j, r j • e j)) :
    u.p v = ∑ j, r j • u.p (e j) ∧
    u.q v = ∑ j, star (r j) • u.q (e j) ∧
    u.t v = ∑ j, r j • u.t (e j) ∧
    u.b v = ∑ j, star (r j) • u.b (e j) := by
  simp only [Operators.atVector, Components.mk.injEq, map_sum, map_smul,
    map_smulₛₗ, starRingEnd_apply] at he
  exact he

def toRelative : Expansion (normal (sampled o f) F) (relative o F h b) :=
  let r := fun x i => (f x).repr (h x (b x i))
  have eq := fun x i => expand_value ((o x).projected (F x)) (h x (b x i)) (f x)
    (fun j => r x i j) (by dsimp only [r]; rw [(f x).sum_repr])
  ⟨fun x i j => r x i j, fun x i => (eq x i).1, fun x i => (eq x i).2.2.1,
    fun x i => (eq x i).2.1, fun x i => (eq x i).2.2.2⟩

def fromRelative (hp : ∀ x v, p x (h x v) = v) (hv : ∀ x, (o x).Vertical (F x) (p x)) :
    Expansion (relative o F h b) (normal (sampled o f) F) :=
  let r := fun x i => (b x).repr (p x (f x i))
  have eq := fun x i => expand_value ((o x).projected (F x)) (f x i) (fun j => h x (b x j))
    (fun j => r x i j) (by
      apply (o x).descends (F x) (p x) (hv x)
      simp only [map_sum, map_smul, hp, r]
      rw [(b x).sum_repr])
  ⟨fun x i j => r x i j, fun x i => (eq x i).1, fun x i => (eq x i).2.2.1,
    fun x i => (eq x i).2.1, fun x i => (eq x i).2.2.2⟩


theorem relative_independent (h' : X → B →ₗ[ℂ] D)
    (hp : ∀ x v, p x (h x v) = v) (hp' : ∀ x v, p x (h' x v) = v)
    (hv : ∀ x, (o x).Vertical (F x) (p x)) :
    relative o F h b = relative o F h' b := by
  funext x r
  exact (o x).descends (F x) (p x) (hv x) _ _ ((hp _ _).trans (hp' _ _).symm)

variable {S U V N Z : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [LieRing N] [LieAlgebra ℂ N] [Module ℝ N]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    [FiniteDimensional ℝ Z]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace Z S] [OpensMeasurableSpace S]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    {L T : X → Type*}
    [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    [∀ x, AddCommGroup (T x)] [∀ x, Module ℝ (T x)]
    (d : (x : X) → Fin n → Direction (M x) (L x))
    (R : (x : X) → Fin n → LiftPair (M x) (T x)) (ζ : X → Fin n → ℝ)
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (π : X → S) [∀ s, CompactSpace {x // π x = s}] {σ : Measure S}
    (ν : (s : S) → Measure {x // π x = s})
    [∀ s, (ν s).IsOpenPosMeasure] [∀ s, IsFiniteMeasureOnCompacts (ν s)]
    (e : (x : X) → M x ≃ₗᵢ[ℂ] U) {k : ℕ}
    {da : Measure Z} [Measure.IsAddHaarMeasure da] {atlas : Bochner.VolumeAtlas σ da}
    {g : Bochner.Balanced atlas a}

/-- Theorem 1.11 with the normal tensors evaluated on a complex frame
of the total space and on lifts of a complex frame of the base. The
two expansions and the cancellation of the horizontal derivatives are
consequences of the hypotheses. -/
theorem relative_correspondence (hn : 0 < n) (hp : ∀ x v, p x (h x v) = v)
    (hv : ∀ x, (o x).Vertical (F x) (p x))
    (hc : Compatible (sampled o f) d) (m : Minimal d R ζ)
    (curv : ∀ x i, (d x i).curvature = 0)
    (hu : Continuous (prime (normal (sampled o f) F)))
    (hw : Continuous (doublePrime (normal (sampled o f) F)))
    {β : Bochner.Primitive g}
    (P : BetaCharts V N k ν (inFrame (relative o F h b) e π) β) (hP : P.Harmonic) :
    (Flat (normal (sampled o f) F) → combinedDegree (sampled o f) F R ζ μ = 0 ∧
      Higgs (normal (sampled o f) F)) ∧
    (Higgs (normal (sampled o f) F) → 0 ≤ combinedDegree (sampled o f) F R ζ μ ∧
      (Flat (normal (sampled o f) F) ↔ combinedDegree (sampled o f) F R ζ μ = 0)) := by
  have hd := (compact_degree (sampled o f) F d R ζ μ hn hc m curv hu hw).2
  refine ⟨fun hF => ⟨hd.1 hF, ?_⟩, hd.2⟩
  exact (fromRelative o F p h f b hp hv).higgs
    (flat_implies_higgs_in_charts P hP ((toRelative o F h f b).flat hF))

end NonlinearBKNMorphism.Frame
