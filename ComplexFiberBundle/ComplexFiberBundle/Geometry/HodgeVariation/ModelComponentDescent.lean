import ComplexFiberBundle.Geometry.HodgeVariation.PullbackDescentCriterion

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
open DeRhamCharts Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w
variable {S G Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}

local notation "F₀" => (ℂ × Z)

/-- Keep the group chart and its identity label explicit while allowing
any actual smooth bundle model in the prescribed surface atlas. -/
abbrev onModel (_hg : ComplexSemisimple H e) (P : Model.{u,v,w} D H) := P

abbrev moved (P : Model.{u,v,w} D H) (t : U) := pullModel (a t) (onModel hg P)

abbrev dst (P : Model.{u,v,w} D H) := SmoothPart F₀ (X := fun _ => S)
  (V := fun _ => (onModel hg P).Total) (fun _ => (onModel hg P).A) c H e

abbrev src (P : Model.{u,v,w} D H) := SmoothPart F₀ (X := Y)
  (V := fun t => (moved hg a P t).Total) (fun t => (moved hg a P t).A)
  (fun t => markedCurveCharts (a t) (c (φ t))) H e

abbrev product (P : Model.{u,v,w} D H) := {z : dst hg c P × U // z.1.1 = φ z.2}

def fixed (P : Model.{u,v,w} D H) (t : U) :=
  fiberMap F₀ (onModel hg P).A (c (φ t)) H e (a t)

def branchEquiv (P : Model.{u,v,w} D H) : src hg c φ a P ≃ product hg c φ P :=
  (Equiv.sigmaCongrRight (fixed hg c φ a P)).trans
    (AllModels.reindex (fun b => GoodFiber F₀ (onModel hg P).A (c b) H e) φ)


abbrev atSource (P : Model.{u,v,w} D H) (t : U) := GoodFiber F₀ (moved hg a P t).A
  (markedCurveCharts (a t) (c (φ t))) H e

abbrev atTarget (P : Model.{u,v,w} D H) (b : B) := GoodFiber F₀ (onModel hg P).A (c b) H e


abbrev ambient (P : Model.{u,v,w} D H) := Space F₀ (X := fun _ => S)
  (V := fun _ => (onModel hg P).Total) (fun _ => (onModel hg P).A) c H e

abbrev forget (P : Model.{u,v,w} D H) : dst hg c P → ambient hg c P := inclusion F₀
  (X := fun _ => S) (V := fun _ => (onModel hg P).Total)
  (fun _ => (onModel hg P).A) c H e


/-- Stable classes in the source, before restricting to the fiberwise
smooth points. -/
abbrev fullSource (P : Model.{u,v,w} D H) := Space F₀ (X := Y)
  (V := fun t => (moved hg a P t).Total) (fun t => (moved hg a P t).A)
  (fun t => markedCurveCharts (a t) (c (φ t))) H e

abbrev fullProduct (P : Model.{u,v,w} D H) :=
  {z : ambient hg c P × U // z.1.1 = φ z.2}

abbrev sourceFamilies (M : ComplexBase U) (P : Model.{u,v,w} D H) :
    Plots (fullSource hg c φ a P) :=
  families F₀ (X := Y) (V := fun t => (moved hg a P t).Total)
    (fun t => (moved hg a P t).A) (fun t => markedCurveCharts (a t) (c (φ t))) H e M

/-- Analytic classifying families with the base coordinate included
before performing analytic descent. -/
def pulledFamilies (M : ComplexBase U) (N : ComplexBase B) (P : Model.{u,v,w} D H) :
    Plots (fullProduct hg c φ P) := fun T q =>
  M.plots T (fun z => (q z).val.2) ∧
  families F₀ (X := fun _ => S)
    (V := fun _ => (onModel hg P).Total) (fun _ => (onModel hg P).A)
    c H e N T (fun z => (q z).val.1)

def fullPair (P : Model.{u,v,w} D H) :
    fullSource hg c φ a P ≃ fullProduct hg c φ P :=
  (Equiv.sigmaCongrRight (fun t => toMarked F₀
    (onModel hg P).A (c (φ t)) H e (a t))).trans
      (AllModels.reindex (fun b => Fiber F₀ (onModel hg P).A (c b) H e) φ)

theorem family_iff (hφ : ComplexBase.Hol M N φ)
    (P : Model.{u,v,w} D H) (T : Parameter) (q : T.Pts → fullSource hg c φ a P) :
    sourceFamilies hg c φ a M P T q ↔
      pulledFamilies hg c φ M N P T (fun t => fullPair hg c φ a P (q t)) := by
  have hs := represents_push (D := T) F₀ (fun t => a (q t).1)
    (fun _ => (onModel hg P).A) (fun t => c (φ (q t).1)) H e
    (fun t => (q t).2.val)
  exact ⟨fun h => ⟨h.1,hφ.map h.1,hs.mpr h.2⟩,fun h => ⟨h.1,hs.mp h.2.2⟩⟩

theorem full_pair_bihol (hφ : ComplexBase.Hol M N φ)
    (P : Model.{u,v,w} D H) :
    let e := fullPair hg c φ a P
    let r := sourceFamilies hg c φ a M P
    let s := pulledFamilies hg c φ M N P
    QuotientHol r s e ∧ QuotientHol s r e.symm := by
  intro f r s
  refine ⟨quotientHol_of_families _ (fun T q => (family_iff hg c φ a hφ P T q).mp),
    quotientHol_of_families _ ?_⟩
  intro T q hq
  apply (family_iff hg c φ a hφ P T (fun t => f.symm (q t))).mpr
  change s T (fun t => f (f.symm (q t)))
  simpa only [Equiv.apply_symm_apply] using hq

def includeSource (P : Model.{u,v,w} D H) :
    src hg c φ a P → fullSource hg c φ a P :=
  inclusion F₀ (X := Y) (V := fun t => (moved hg a P t).Total)
    (fun t => (moved hg a P t).A) (fun t => markedCurveCharts (a t) (c (φ t))) H e

def includeProduct (P : Model.{u,v,w} D H) :
    product hg c φ P → fullProduct hg c φ P :=
  fun z => ⟨(forget hg c P z.val.1,z.val.2),z.property⟩


theorem descend_component (hφ : ComplexBase.Hol M N φ)
    (P : Model.{u,v,w} D H) :
    let e := branchEquiv hg c φ a P
    let r := inducedPlots (Saturated (sourceFamilies hg c φ a M P)) (includeSource hg c φ a P)
    let s := inducedPlots (Saturated (pulledFamilies hg c φ M N P)) (includeProduct hg c φ P)
    (∀ T q, r T q → s T (fun t => e (q t))) ∧
    (∀ T q, s T q → r T (fun t => e.symm (q t))) := by
  intro f r s
  have hh := full_pair_bihol hg c φ a hφ P
  constructor
  · intro T q hq
    exact hh.1.2.2 T (fun t => includeSource hg c φ a P (q t)) hq
  · intro T q hq
    have hb (z : product hg c φ P) :
        (fullPair hg c φ a P).symm (includeProduct hg c φ P z) =
          includeSource hg c φ a P (f.symm z) := by
      obtain ⟨x,rfl⟩ := f.surjective z
      rw [f.symm_apply_apply]
      exact (fullPair hg c φ a P).symm_apply_apply (includeSource hg c φ a P x)
    have hs := hh.2.2.2 T (fun t => includeProduct hg c φ P (q t)) hq
    simp only [hb] at hs
    exact hs

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
end
