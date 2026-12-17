import ComplexFiberBundle.Geometry.FlatBundles.FlatDifferentialAtlas

/-! # Horizontal products transported by a comparison isomorphism

A biholomorphism over the base which intertwines two splittings
transports whole-fiber horizontal trivializations. The trivializations
retain their original fiber labels, hence their entire bundle core.
-/

noncomputable section

open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

universe u
variable {M X S Y : ComplexManifold.{u}} {ι : Type u}
  {p : M.carrier → S.carrier} {π : X.carrier → S.carrier}
  {σ : ∀ x, TangentSequence.HorizontalLift (E := M.model) (B := S.model) p x}
  {τ : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := S.model) π x}
  (A : HorizontalProducts X S Y π τ ι)
  (e : M.carrier ≃ₜ X.carrier)

local notation "JM" => 𝓘(ℂ,M.model)
local notation "JX" => 𝓘(ℂ,X.model)
local notation "JS" => 𝓘(ℂ,S.model)

/-- Composition with the comparison, viewed as a trivialization of
the given projection on the source. -/
def comparisonChart (over : ∀ x, π (e x) = p x) (i : ι) : Bundle.Trivialization Y.carrier p where
  toOpenPartialHomeomorph := ((A.chart i).compHomeomorph e).toOpenPartialHomeomorph
  baseSet := (A.chart i).baseSet
  open_baseSet := (A.chart i).open_baseSet
  source_eq := by
    rw [((A.chart i).compHomeomorph e).source_eq]
    exact congrArg (fun f => f ⁻¹' (A.chart i).baseSet) (show π ∘ e = p from funext over)
  target_eq := ((A.chart i).compHomeomorph e).target_eq
  proj_toFun x hx := (((A.chart i).compHomeomorph e).proj_toFun x hx).trans (over x)

variable (he : MDifferentiable 𝓘(ℂ,M.model) 𝓘(ℂ,X.model) e)
  (he' : MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,M.model) e.symm)
  (over : ∀ x, π (e x) = p x)
  (transport : ∀ x (μ : S.model), mfderiv 𝓘(ℂ,M.model) 𝓘(ℂ,X.model) e x ((σ x).val μ) =
    (τ (e x)).val μ)

include he he' transport in
/-- The inverse comparison transports a horizontal vector back to the
horizontal vector with the same base component. -/
theorem inverse_horizontal (z : X.carrier) (v : S.model) :
    mfderiv JX JM e.symm z ((τ z).val v) = (σ (e.symm z)).val v := by
  have tr := transport (e.symm z) v
  rw [e.apply_symm_apply] at tr
  have eq := mfderiv_comp_apply (e.symm z) (he' _) (he _) ((σ (e.symm z)).val v)
  rw [show e.symm ∘ e = id from funext e.symm_apply_apply, mfderiv_id, e.apply_symm_apply] at eq
  rw [← tr]
  exact eq.symm

/-- Pull whole-fiber horizontal products back along a biholomorphism
over the base which identifies the two horizontal splittings. -/
def pullComparison : HorizontalProducts M S Y p σ ι where
  chart := A.comparisonChart e over
  indexAt := A.indexAt
  covers := A.covers
  forward i x hx := (A.forward i (e x) hx).comp x (he x)
  inverse i z hz := (he' _).comp z (A.inverse i z hz)
  horizontal i b hb y v := by
    let h (t : S.carrier) := (A.chart i).toOpenPartialHomeomorph.symm (t,y)
    change mfderiv JS JM (e.symm ∘ h) b v = (σ (e.symm (h b))).val v
    have dh : MDifferentiableAt JS JX h b := A.plaque_diff i hb y
    have hr : mfderiv JS JX h b v = (τ (h b)).val v := A.horizontal i b hb y v
    erw [mfderiv_comp_apply b (he' _) dh, hr]
    exact inverse_horizontal e he he' transport (h b) v

theorem pullComparison_chart (i : ι) (x : M.carrier) :
    (A.pullComparison e he he' over transport).chart i x = A.chart i (e x) := rfl

theorem pullComparison_symm (i : ι) (z : S.carrier × Y.carrier) :
    ((A.pullComparison e he he' over transport).chart i).toOpenPartialHomeomorph.symm z =
      e.symm ((A.chart i).toOpenPartialHomeomorph.symm z) := rfl

theorem pullComparison_coordChange (i j : ι) (b : S.carrier) (y : Y.carrier) :
    (A.pullComparison e he he' over transport).core.coordChange i j b y =
      A.core.coordChange i j b y := by
  change (A.chart j (e (e.symm ((A.chart i).toOpenPartialHomeomorph.symm (b,y))))).2 =
    (A.chart j ((A.chart i).toOpenPartialHomeomorph.symm (b,y))).2
  rw [e.apply_symm_apply]

private theorem core_eq_of_data {B F : Type u} [TopologicalSpace B] [TopologicalSpace F]
    {C D : FiberBundleCore ι B F}
    (hb : C.baseSet = D.baseSet) (hi : C.indexAt = D.indexAt)
    (hc : C.coordChange = D.coordChange) : C = D := by
  cases C
  cases D
  dsimp only at hb hi hc
  cases hb
  cases hi
  cases hc
  rfl

/-- The transported products have exactly the original bundle core. -/
theorem pullComparison_core : (A.pullComparison e he he' over transport).core = A.core := by
  refine core_eq_of_data ?_ ?_ ?_
  · rfl
  · rfl
  exact funext fun i => funext fun j => funext fun b => funext fun y =>
    A.pullComparison_coordChange e he he' over transport i j b y

end NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts
