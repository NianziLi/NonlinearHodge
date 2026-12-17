import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyingType
import ComplexFiberBundle.Geometry.HodgeVariation.TransportInFamilyQuotients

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

/-- Pullback of a dependent collection along the base map. -/
def reindex (Q : B → Type*) (φ : U → B) :
    (Σ t, Q (φ t)) ≃ {z : (Σ b, Q b) × U // z.1.1 = φ z.2} where
  toFun z := ⟨(⟨φ z.1,z.2⟩,z.1),rfl⟩
  invFun z := ⟨z.val.2,z.property ▸ z.val.1.2⟩
  left_inv := by intro z; rfl
  right_inv := by
    rintro ⟨⟨⟨b,y⟩,t⟩,h⟩
    change b = φ t at h
    subst b
    rfl

abbrev moved (δ : Model.Index.{u,v,w} D hg) (t : U) := pullModel (a t) (Model.representative δ)

omit [TopologicalSpace U] in
theorem all_labels (t : U) (P : Model.{u,v,w} (markedSurface (a t) D) H) :
    ∃! δ : Model.Index.{u,v,w} D hg, SmoothIsom P.A (moved hg a δ t).A := by
  have hδ (δ : Model.Index.{u,v,w} D hg) : Model.label hg (moved hg a δ t) = markedIndexEquiv (a t) D hg δ := by
    rw [moved,← markedIndexEquiv_label, Model.label_representative]
  let J := markedIndexEquiv.{u,v,w} (a t) D hg
  refine ⟨J.symm (Model.label hg P),(Model.label_iff_isom hg _ _).mp ?_,?_⟩
  · rw [hδ]
    exact (J.apply_symm_apply _).symm
  · intro δ h
    have he := (Model.label_iff_isom hg _ _).mpr h
    rw [hδ] at he
    exact J.eq_symm_apply.mpr he.symm

abbrev dst (δ : Model.Index.{u,v,w} D hg) := SmoothPart F₀ (X := fun _ => S)
  (V := fun _ => (Model.representative δ).Total) (fun _ => (Model.representative δ).A) c H e

abbrev src (δ : Model.Index.{u,v,w} D hg) := SmoothPart F₀ (X := Y)
  (V := fun t => (moved hg a δ t).Total) (fun t => (moved hg a δ t).A)
  (fun t => markedCurveCharts (a t) (c (φ t))) H e

abbrev product (δ : Model.Index.{u,v,w} D hg) := {z : dst hg c δ × U // z.1.1 = φ z.2}

def fixed (δ : Model.Index.{u,v,w} D hg) (t : U) :=
  fiberMap F₀ (Model.representative δ).A (c (φ t)) H e (a t)

def branchEquiv (δ : Model.Index.{u,v,w} D hg) : src hg c φ a δ ≃ product hg c φ δ :=
  (Equiv.sigmaCongrRight (fixed hg c φ a δ)).trans
    (reindex (fun b => GoodFiber F₀ (Model.representative δ).A (c b) H e) φ)

/-- A separate representative and its own total space, real model and
atlas index may be used for each actual smooth isomorphism type. -/
def allEquiv : (Σ δ : Model.Index.{u,v,w} D hg, src hg c φ a δ) ≃ Σ δ : Model.Index.{u,v,w} D hg, product hg c φ δ :=
  Equiv.sigmaCongrRight (branchEquiv hg c φ a)

def compare : (Σ δ : Model.Index.{u,v,w} D hg, src hg c φ a δ) → Σ δ : Model.Index.{u,v,w} D hg, dst hg c δ :=
  fun z => ⟨z.1,(branchEquiv hg c φ a z.1 z.2).val.1⟩

def sourcePlots (M : ComplexBase U) : Plots (Σ δ : Model.Index.{u,v,w} D hg, src hg c φ a δ) :=
  sumPlots (fun δ => smoothPlots F₀ (X := Y) (V := fun t => (moved hg a δ t).Total)
    (fun t => (moved hg a δ t).A) (fun t => markedCurveCharts (a t) (c (φ t))) H e M)

def targetPlots (N : ComplexBase B) : Plots (Σ δ : Model.Index.{u,v,w} D hg, dst hg c δ) :=
  sumPlots (fun δ => smoothPlots F₀ (X := fun _ => S)
    (V := fun _ => (Model.representative δ).Total) (fun _ => (Model.representative δ).A) c H e N)

theorem forward (hφ : ComplexBase.Hol M N φ) (T : Parameter)
    (q : T.Pts → Σ δ : Model.Index.{u,v,w} D hg, src hg c φ a δ) (hq : sourcePlots hg c φ a M T q) :
    targetPlots hg c N T (fun t => compare hg c φ a (q t)) := by
  exact sumPlots.map (fun δ => comparison F₀ (X := fun _ => S)
    (V := fun _ => (Model.representative δ).Total) (fun _ => (Model.representative δ).A)
      c H e (φ := φ) a) (fun δ => comparison_hol F₀
        (X := fun _ => S) (V := fun _ => (Model.representative δ).Total)
          (fun _ => (Model.representative δ).A) c H e a hφ) hq

abbrev atSource (δ : Model.Index.{u,v,w} D hg) (t : U) := GoodFiber F₀ (moved hg a δ t).A
  (markedCurveCharts (a t) (c (φ t))) H e

abbrev atTarget (δ : Model.Index.{u,v,w} D hg) (b : B) := GoodFiber F₀ (Model.representative δ).A (c b) H e

def sourceFiberPlots (t : U) : Plots (Σ δ : Model.Index.{u,v,w} D hg, atSource hg c φ a δ t) :=
  sumPlots (fun δ => fiberPlots F₀ (moved hg a δ t).A (markedCurveCharts (a t) (c (φ t))) H e)

def targetFiberPlots (b : B) : Plots (Σ δ : Model.Index.{u,v,w} D hg, atTarget hg c δ b) :=
  sumPlots (fun δ => fiberPlots F₀ (Model.representative δ).A (c b) H e)

def atEquiv (t : U) : (Σ δ : Model.Index.{u,v,w} D hg, atSource hg c φ a δ t) ≃ Σ δ : Model.Index.{u,v,w} D hg, atTarget hg c δ (φ t) :=
  Equiv.sigmaCongrRight (fun δ => fixed hg c φ a δ t)

omit [TopologicalSpace U] [TopologicalSpace B] in
theorem at_bihol (t : U) :
    let J := atEquiv.{u,v,w} (D := D) hg c φ a t
    (∀ T q, sourceFiberPlots hg c φ a t T q →
      targetFiberPlots hg c (φ t) T (fun z => J (q z))) ∧
    (∀ T q, targetFiberPlots hg c (φ t) T q →
      sourceFiberPlots hg c φ a t T (fun z => J.symm (q z))) := by
  have hf (δ : Model.Index.{u,v,w} D hg) :=
    fiberMap_bihol F₀ (Model.representative δ).A (c (φ t)) H e (a t)
  exact sumPlots.equiv (fun δ : Model.Index.{u,v,w} D hg => fixed hg c φ a δ t) (fun δ => (hf δ).1)
    (fun δ => (hf δ).2)

abbrev ambient (δ : Model.Index.{u,v,w} D hg) := Space F₀ (X := fun _ => S)
  (V := fun _ => (Model.representative δ).Total) (fun _ => (Model.representative δ).A) c H e

abbrev forget (δ : Model.Index.{u,v,w} D hg) : dst hg c δ → ambient hg c δ := inclusion F₀
  (X := fun _ => S) (V := fun _ => (Model.representative δ).Total)
  (fun _ => (Model.representative δ).A) c H e

def jointPlots (r : ∀ δ : Model.Index.{u,v,w} D hg, Plots (ambient hg c δ)) : Plots (Σ δ : Model.Index.{u,v,w} D hg, dst hg c δ) :=
  sumPlots fun δ => inducedPlots (Saturated (r δ)) (forget hg c δ)

omit [TopologicalSpace B] in
/-- The geometric chart test may be applied separately to each type. -/
theorem combine (r : ∀ δ : Model.Index.{u,v,w} D hg, Plots (ambient hg c δ))
    (hr : ∀ (δ : Model.Index.{u,v,w} D hg) T q,
      smoothPlots F₀ (X := Y) (V := fun t => (moved hg a δ t).Total)
        (fun t => (moved hg a δ t).A) (fun t => markedCurveCharts (a t) (c (φ t))) H e M T q →
      inducedPlots (Saturated (r δ)) (forget hg c δ) T
        (fun z => (branchEquiv hg c φ a δ (q z)).val.1)) :
    ∀ T q, sourcePlots hg c φ a M T q → jointPlots hg c r T (fun z => compare hg c φ a (q z)) := by
  intro T q hq
  exact sumPlots.map (fun δ : Model.Index.{u,v,w} D hg => fun x => (branchEquiv hg c φ a δ x).val.1) hr hq

/-- The fixed-type geometric equivalence, all actual labels, the
family-plot map on the total space, and both directions of every smooth
fiber map. Only the first projection of the total comparison is tested
on plots here. -/
theorem comparison_actual (hφ : ComplexBase.Hol M N φ) :
    (∀ t : U, ∀ P : Model.{u,v,w} (markedSurface (a t) D) H,
      ∃! δ : Model.Index.{u,v,w} D hg, SmoothIsom P.A (moved hg a δ t).A) ∧
    (∀ δ : Model.Index.{u,v,w} D hg, PlotOpen (sourcePlots hg c φ a M) {x | x.1 = δ} ∧
      PlotOpen (targetPlots hg c N) {x | x.1 = δ}) ∧
    (∀ T q, sourcePlots (D := D) hg c φ a M T q →
      targetPlots hg c N T (fun t => compare hg c φ a (q t))) ∧
    (∀ x : (Σ δ : Model.Index.{u,v,w} D hg, src hg c φ a δ),
      let y := allEquiv hg c φ a x
      y.1 = x.1 ∧ y.2.val.2 = x.2.1 ∧
      (compare hg c φ a x).2 = y.2.val.1 ∧
      (compare hg c φ a x).2.1 = φ x.2.1 ∧
      (compare hg c φ a x).2.2.val.val =
        (markedClassEquiv (a x.2.1) (Model.representative x.1).A (c (φ x.2.1)) H e F₀).symm
          x.2.2.val.val) ∧
    ∀ t : U, let J := atEquiv.{u,v,w} (D := D) hg c φ a t
      (∀ T q, sourceFiberPlots hg c φ a t T q →
        targetFiberPlots hg c (φ t) T (fun z => J (q z))) ∧
      (∀ T q, targetFiberPlots hg c (φ t) T q →
        sourceFiberPlots hg c φ a t T (fun z => J.symm (q z))) := by
  exact ⟨all_labels hg a,fun _ => ⟨sumPlots.component_open _,sumPlots.component_open _⟩,
    forward hg c φ a hφ,fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩,at_bihol hg c φ a⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
