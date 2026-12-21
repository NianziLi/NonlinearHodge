import NonlinearBKNMorphism.Geometry.ComplexBundles.ConjugateTangent
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth families in the Dolbeault operator correspondence

In adapted frames the quotient splitting is measured on the conjugate
base. The (0,1) subbundle is a graph over the entire conjugate tangent.
Smoothness of each is tested in its own coordinates. The two tests agree
by projection to, and inclusion of, the base in each local product. -/

noncomputable section
open scoped ContDiff

namespace NonlinearHodge.PaperGeometry.ComplexConnections

universe u v
variable {X : Type u} [TopologicalSpace X]
    {E B : X → Type v} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    (df : (x : X) → E x →ₗ[ℂ] B x)
    {T U V I : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

/-- Product frames for a reference complexified tangent decomposition.
The base component of the tangent frame is the pullback frame of df. -/
structure RelativeFrames (T U V I : Type*) [TopologicalSpace T]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] where
  chart : I → OpenPartialHomeomorph X T
  cover : ∀ x : X, ∃ i, x ∈ (chart i).source
  tangent : (i : I) → (x : (chart i).source) → E x.val ≃ₗ[ℂ] U × V
  base : (i : I) → (x : (chart i).source) → B x.val ≃ₗ[ℂ] U
  project : ∀ i x v, (tangent i x v).1 = base i x (df x.val v)

variable {df} (F : RelativeFrames df T U V I)

include F in
omit [NormedSpace ℝ T] [NormedSpace ℝ U] [NormedSpace ℝ V] in
theorem RelativeFrames.surjective (x : X) : Function.Surjective (df x) := by
  obtain ⟨i, hx⟩ := F.cover x
  let y : (F.chart i).source := ⟨x, hx⟩
  intro b
  refine ⟨(F.tangent i y).symm (F.base i y b,0), (F.base i y).injective ?_⟩
  rw [← F.project i y, LinearEquiv.apply_symm_apply]

/-- A smooth quotient splitting, tested on the total space of each
pullback base chart. Its complementary component is already the identity. -/
def RelativeFrames.OperatorSmooth (d : (x : X) → DolbeaultOperator (df x)) : Prop :=
  ∀ i, ∃ g : T × U → U × V,
    ContDiffOn ℝ ∞ g ((F.chart i).target ×ˢ Set.univ) ∧
    ∀ (x : (F.chart i).source) (b : B x.val),
      (F.tangent i x) (((d x.val).val (toConj b)).1) = g (F.chart i x, F.base i x b)

/-- A smooth (0,1) graph subbundle, tested on each total tangent chart.
Its graph is taken over the full reference conjugate tangent summand. -/
def RelativeFrames.SpaceSmooth (W : (x : X) → CompatibleSpace (df x)) : Prop :=
  ∀ i, ∃ G : T × (U × V) → U × V,
    ContDiffOn ℝ ∞ G ((F.chart i).target ×ˢ Set.univ) ∧
    ∀ (x : (F.chart i).source) (e : SplitComplexification (E x.val)),
      e ∈ (W x.val).anti ↔ (F.tangent i x) e.1 =
        G (F.chart i x, F.tangent i x (ofConj e.2))

theorem RelativeFrames.operatorSmooth_iff_spaceSmooth
    (d : (x : X) → DolbeaultOperator (df x)) :
    F.OperatorSmooth d ↔ F.SpaceSmooth
      (fun x => (compatibleSpaceEquiv (df x) (F.surjective x)) (d x)) := by
  constructor
  · intro h i
    obtain ⟨g, hg, eq⟩ := h i
    refine ⟨fun z => g (z.1,z.2.1), hg.comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun z hz => ⟨hz.1, trivial⟩), ?_⟩
    intro x e
    change e ∈ ((d x.val).inducedSpace _ (F.surjective x.val)).space ↔ _
    dsimp only
    rw [mem_inducedSpace_iff, F.project i x (ofConj e.2), ← eq x]
    exact (F.tangent i x).injective.eq_iff.symm
  · intro h i
    obtain ⟨G, hG, eq⟩ := h i
    refine ⟨fun z => G (z.1, z.2, 0), hG.comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun z hz => ⟨hz.1, trivial⟩), ?_⟩
    intro x b
    let w := (F.tangent i x).symm (F.base i x b, 0)
    have hw : df x.val w = b := by
      apply (F.base i x).injective
      rw [← F.project i x, show F.tangent i x w = _ from (F.tangent i x).apply_symm_apply _]
    let e : SplitComplexification (E x.val) := (((d x.val).val (toConj b)).1,toConj w)
    have he : e ∈ ((d x.val).inducedSpace _ (F.surjective x.val)).space := by
      apply (mem_inducedSpace_iff _ _ _).2
      change ((d x.val).val (toConj b)).1 = ((d x.val).val (toConj (df x.val w))).1
      rw [hw]
    have hh := (eq x e).1 he
    change F.tangent i x (((d x.val).val (toConj b)).1) = G (_, F.tangent i x w) at hh
    simpa only [w, LinearEquiv.apply_symm_apply] using hh

/-- The mutually inverse constructions on all fibers restrict to an
equivalence of smooth global families. -/
def RelativeFrames.smoothDolbeaultEquiv :
    {d : (x : X) → DolbeaultOperator (df x) // F.OperatorSmooth d} ≃
    {W : (x : X) → CompatibleSpace (df x) // F.SpaceSmooth W} :=
  (Equiv.piCongrRight fun x => compatibleSpaceEquiv (df x) (F.surjective x)).subtypeEquiv
    (fun d => F.operatorSmooth_iff_spaceSmooth d)

end NonlinearHodge.PaperGeometry.ComplexConnections
