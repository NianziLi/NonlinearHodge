import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHiggsCharts
import ComplexFiberBundle.Geometry.HodgeVariation.PullbackDescentCriterion

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w
variable {S G Z κ η ι μ : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}
    (d : ∀ t, μ → OpenPartialHomeomorph (Y t) ℂ)
    (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (a t) (c (φ t))))

local notation "F₀" => (ℂ × Z)

/-- Use the given source curve atlas, including at all singular parameters.
The model of each smooth bundle is allowed its own atlas and tangent space. -/
abbrev original (δ : Model.Index.{u,v,w} D hg) := SmoothPart F₀ (X := Y)
  (V := fun t => (moved hg a δ t).Total) (fun t => (moved hg a δ t).A)
  d H e

def originalPlots (M : ComplexBase U) :
    Plots (Σ δ : Model.Index.{u,v,w} D hg, original hg a d δ) :=
  sumPlots fun δ => smoothPlots F₀ (X := Y)
    (V := fun t => (moved hg a δ t).Total) (fun t => (moved hg a δ t).A) d H e M

def rechartBranch (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (a t) (c (φ t))))
    (δ : Model.Index.{u,v,w} D hg) :
    original hg a d δ ≃ src hg c φ a δ :=
  h.regular F₀ (V := fun t => (moved hg a δ t).Total) (fun t => (moved hg a δ t).A) H e

def rechartAll (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (a t) (c (φ t)))) :
    (Σ δ : Model.Index.{u,v,w} D hg, original hg a d δ) ≃
      Σ δ : Model.Index.{u,v,w} D hg, src hg c φ a δ :=
  Equiv.sigmaCongrRight (rechartBranch hg c φ a d h)

omit [TopologicalSpace B] in
theorem rechartAll_plots :
    let r := rechartAll.{u,v,w} (D := D) hg c φ a d h
    (∀ T q, originalPlots hg a d M T q →
      sourcePlots hg c φ a M T (fun z => r (q z))) ∧
    (∀ T q, sourcePlots hg c φ a M T q →
      originalPlots hg a d M T (fun z => r.symm (q z))) :=
  sumPlots.equiv (rechartBranch hg c φ a d h)
    (fun δ => h.regular_hol F₀ (V := fun t => (moved hg a δ t).Total)
      (fun t => (moved hg a δ t).A) H e)
    (fun δ => h.symm.regular_hol F₀ (V := fun t => (moved hg a δ t).Total)
      (fun t => (moved hg a δ t).A) H e)

abbrev originalFiber (t : U) (δ : Model.Index.{u,v,w} D hg) :=
  GoodFiber F₀ (moved hg a δ t).A (d t) H e

def originalFiberPlots (t : U) :
    Plots (Σ δ : Model.Index.{u,v,w} D hg, originalFiber hg a d t δ) :=
  sumPlots fun δ => fiberPlots F₀ (moved hg a δ t).A (d t) H e

def rechartFixed (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (a t) (c (φ t))))
    (t : U) :
    (Σ δ : Model.Index.{u,v,w} D hg, originalFiber hg a d t δ) ≃
      Σ δ : Model.Index.{u,v,w} D hg, atSource hg c φ a δ t :=
  Equiv.sigmaCongrRight fun δ => h.goodFiber F₀ (moved hg a δ t).A H e

omit [TopologicalSpace B] in
theorem rechartFixed_plots (t : U) :
    let r := rechartFixed.{u,v,w} (D := D) hg c φ a d h t
    (∀ T q, originalFiberPlots hg a d t T q →
      sourceFiberPlots hg c φ a t T (fun z => r (q z))) ∧
    (∀ T q, sourceFiberPlots hg c φ a t T q →
      originalFiberPlots hg a d t T (fun z => r.symm (q z))) :=
  sumPlots.equiv (fun δ => h.goodFiber F₀ (moved hg a δ t).A H e)
    (fun δ => h.good_map F₀ (moved hg a δ t).A H e)
    (fun δ => h.symm.good_map F₀ (moved hg a δ t).A H e)

/-- The equivalence is the one induced first by the identity on each
pair and then by transport through the given family of isomorphisms. -/
def namedPullback (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (a t) (c (φ t)))) :
    (Σ δ : Model.Index.{u,v,w} D hg, original hg a d δ) ≃
      Σ δ : Model.Index.{u,v,w} D hg, product hg c φ δ :=
  (rechartAll hg c φ a d h).trans (allEquiv hg c φ a)

theorem original_pullback (hφ : ComplexBase.Hol M N φ) :
    let e₀ := namedPullback.{u,v,w} (D := D) hg c φ a d h
    (∀ t : U, ∀ P : Model.{u,v,w} (markedSurface (a t) D) H,
      ∃! δ : Model.Index.{u,v,w} D hg, SmoothIsom P.A (moved hg a δ t).A) ∧
    (∀ δ : Model.Index.{u,v,w} D hg, PlotOpen (originalPlots hg a d M) {x | x.1 = δ} ∧
      PlotOpen (targetPlots hg c N) {x | x.1 = δ}) ∧
    (∀ x, (e₀ x).1 = x.1 ∧ (e₀ x).2.val.2 = x.2.1 ∧
      (e₀ x).2.val.1.1 = φ x.2.1) ∧
    (∀ T q, originalPlots hg a d M T q → productPlots hg c φ M N T (fun z => e₀ (q z))) ∧
    (∀ T q, originalPlots hg a d M T q →
      descendedPlots hg c φ M N T (fun z => e₀ (q z))) ∧
    (∀ T q, descendedPlots hg c φ M N T q →
      originalPlots hg a d M T (fun z => e₀.symm (q z))) ∧
    ((∀ T q, productPlots hg c φ M N T q →
      originalPlots hg a d M T (fun z => e₀.symm (q z))) ↔
      productPlots.{u,v,w} (D := D) hg c φ M N = descendedPlots hg c φ M N) ∧
    ∀ t : U, let J := (rechartFixed.{u,v,w} (D := D) hg c φ a d h t).trans (atEquiv hg c φ a t)
      (∀ T q, originalFiberPlots hg a d t T q →
        targetFiberPlots hg c (φ t) T (fun z => J (q z))) ∧
      (∀ T q, targetFiberPlots hg c (φ t) T q →
        originalFiberPlots hg a d t T (fun z => J.symm (q z))) := by
  intro e₀
  let R := rechartAll.{u,v,w} (D := D) hg c φ a d h
  obtain ⟨h₁,h₂⟩ := rechartAll_plots.{u,v,w} (D := D) hg c φ a d h
  obtain ⟨h₃,h₄⟩ := descend_all_types.{u,v,w} (D := D) hg c φ a hφ
  refine ⟨all_labels hg a,fun _ => ⟨sumPlots.component_open _,sumPlots.component_open _⟩,
    fun _ => ⟨rfl,rfl,rfl⟩,fun T q hq => product_forward hg c φ a hφ T _ (h₁ T q hq),
    fun T q hq => h₃ T _ (h₁ T q hq),fun T q hq => h₂ T _ (h₄ T q hq),?_,?_⟩
  · have h₀ := inverse_iff_descent.{u,v,w} (D := D) hg c φ a hφ
    dsimp only at h₀
    rw [← h₀]
    refine ⟨fun h₅ T q hq => ?_,fun h₅ T q hq => h₂ T _ (h₅ T q hq)⟩
    have hs := h₁ T _ (h₅ T q hq)
    change sourcePlots hg c φ a M T
      (fun z => R (R.symm ((allEquiv hg c φ a).symm (q z)))) at hs
    simpa only [Equiv.apply_symm_apply] using hs
  · intro t
    obtain ⟨ha,hb⟩ := rechartFixed_plots.{u,v,w} (D := D) hg c φ a d h t
    obtain ⟨hc,hd⟩ := at_bihol.{u,v,w} (D := D) hg c φ a t
    exact ⟨fun T q hq => hc T _ (ha T q hq), fun T q hq => hb T _ (hd T q hq)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
