import ComplexFiberBundle.Geometry.HodgeVariation.ActualModelPullback

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w
variable {S G Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}

local notation "F₀" => (ℂ × Z)


/-- Stable classes in the source, before restricting to the fiberwise
smooth points. -/
abbrev fullSource (δ : Model.Index.{u,v,w} D hg) := Space F₀ (X := Y)
  (V := fun t => (moved hg a δ t).Total) (fun t => (moved hg a δ t).A)
  (fun t => markedCurveCharts (a t) (c (φ t))) H e

abbrev fullProduct (δ : Model.Index.{u,v,w} D hg) :=
  {z : ambient hg c δ × U // z.1.1 = φ z.2}

abbrev sourceFamilies (M : ComplexBase U) (δ : Model.Index.{u,v,w} D hg) :
    Plots (fullSource hg c φ a δ) :=
  families F₀ (X := Y) (V := fun t => (moved hg a δ t).Total)
    (fun t => (moved hg a δ t).A) (fun t => markedCurveCharts (a t) (c (φ t))) H e M

/-- Analytic classifying families with the base coordinate included
before performing analytic descent. -/
def pulledFamilies (M : ComplexBase U) (N : ComplexBase B) (δ : Model.Index.{u,v,w} D hg) :
    Plots (fullProduct hg c φ δ) := fun T q =>
  M.plots T (fun z => (q z).val.2) ∧
  families F₀ (X := fun _ => S)
    (V := fun _ => (Model.representative δ).Total) (fun _ => (Model.representative δ).A)
    c H e N T (fun z => (q z).val.1)

def fullPair (δ : Model.Index.{u,v,w} D hg) :
    fullSource hg c φ a δ ≃ fullProduct hg c φ δ :=
  (Equiv.sigmaCongrRight (fun t => toMarked F₀
    (Model.representative δ).A (c (φ t)) H e (a t))).trans
      (reindex (fun b => Fiber F₀ (Model.representative δ).A (c b) H e) φ)

theorem family_iff (hφ : ComplexBase.Hol M N φ)
    (δ : Model.Index.{u,v,w} D hg) (T : Parameter) (q : T.Pts → fullSource hg c φ a δ) :
    sourceFamilies hg c φ a M δ T q ↔
      pulledFamilies hg c φ M N δ T (fun t => fullPair hg c φ a δ (q t)) := by
  have hs := represents_push (D := T) F₀ (fun t => a (q t).1)
    (fun _ => (Model.representative δ).A) (fun t => c (φ (q t).1)) H e
    (fun t => (q t).2.val)
  exact ⟨fun h => ⟨h.1,hφ.map h.1,hs.mpr h.2⟩,fun h => ⟨h.1,hs.mp h.2.2⟩⟩

theorem full_pair_bihol (hφ : ComplexBase.Hol M N φ)
    (δ : Model.Index.{u,v,w} D hg) :
    let e := fullPair hg c φ a δ
    let r := sourceFamilies hg c φ a M δ
    let s := pulledFamilies hg c φ M N δ
    QuotientHol r s e ∧ QuotientHol s r e.symm := by
  intro f r s
  refine ⟨quotientHol_of_families _ (fun T q => (family_iff hg c φ a hφ δ T q).mp),
    quotientHol_of_families _ ?_⟩
  intro T q hq
  apply (family_iff hg c φ a hφ δ T (fun t => f.symm (q t))).mpr
  change s T (fun t => f (f.symm (q t)))
  simpa only [Equiv.apply_symm_apply] using hq

def includeSource (δ : Model.Index.{u,v,w} D hg) :
    src hg c φ a δ → fullSource hg c φ a δ :=
  inclusion F₀ (X := Y) (V := fun t => (moved hg a δ t).Total)
    (fun t => (moved hg a δ t).A) (fun t => markedCurveCharts (a t) (c (φ t))) H e

def includeProduct (δ : Model.Index.{u,v,w} D hg) :
    product hg c φ δ → fullProduct hg c φ δ :=
  fun z => ⟨(forget hg c δ z.val.1,z.val.2),z.property⟩

def descendedPlots (M : ComplexBase U) (N : ComplexBase B) :
    Plots (Σ δ : Model.Index.{u,v,w} D hg, product hg c φ δ) :=
  sumPlots fun δ => inducedPlots (Saturated (pulledFamilies hg c φ M N δ))
    (includeProduct hg c φ δ)

theorem descend_component (hφ : ComplexBase.Hol M N φ)
    (δ : Model.Index.{u,v,w} D hg) :
    let e := branchEquiv hg c φ a δ
    let r := inducedPlots (Saturated (sourceFamilies hg c φ a M δ)) (includeSource hg c φ a δ)
    let s := inducedPlots (Saturated (pulledFamilies hg c φ M N δ)) (includeProduct hg c φ δ)
    (∀ T q, r T q → s T (fun t => e (q t))) ∧
    (∀ T q, s T q → r T (fun t => e.symm (q t))) := by
  intro f r s
  have hh := full_pair_bihol hg c φ a hφ δ
  constructor
  · intro T q hq
    exact hh.1.2.2 T (fun t => includeSource hg c φ a δ (q t)) hq
  · intro T q hq
    have hb (z : product hg c φ δ) :
        (fullPair hg c φ a δ).symm (includeProduct hg c φ δ z) =
          includeSource hg c φ a δ (f.symm z) := by
      obtain ⟨x,rfl⟩ := f.surjective z
      rw [f.symm_apply_apply]
      exact (fullPair hg c φ a δ).symm_apply_apply (includeSource hg c φ a δ x)
    have hs := hh.2.2.2 T (fun t => includeProduct hg c φ δ (q t)) hq
    simp only [hb] at hs
    exact hs

/-- Disjoint union of the descended comparisons. Here descent takes
place after pulling back the classifying families. -/
theorem descend_all_types (hφ : ComplexBase.Hol M N φ) :
    let e := allEquiv.{u,v,w} (D := D) hg c φ a
    (∀ T q, sourcePlots hg c φ a M T q →
      descendedPlots hg c φ M N T (fun z => e (q z))) ∧
    (∀ T q, descendedPlots hg c φ M N T q →
      sourcePlots hg c φ a M T (fun z => e.symm (q z))) :=
  sumPlots.equiv (branchEquiv hg c φ a) (fun δ => (descend_component hg c φ a hφ δ).1)
    (fun δ => (descend_component hg c φ a hφ δ).2)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
