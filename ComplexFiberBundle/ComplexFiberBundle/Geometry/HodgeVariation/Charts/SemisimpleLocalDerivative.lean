import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleMarkedReconstruction

/-! # The local Betti derivative in the semisimple comparison

A germ of marking coordinates suffices to identify the vertical tangent
and to characterize the flat lift. No global marked product is required.
-/

noncomputable section

open Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2500000

universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {x : D.total.carrier}
  {W V H K Z : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [AddCommGroup Z] [Module ℂ Z]
  {energy : S.model × V → ℝ} {q : S.model → H × K → W}
  {transition : S.model → W → V} {field : S.model → S.model → W → W} {y : H × K}

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IV" => 𝓘(ℝ,V)
local notation "basePoint" => D.projection x
local notation "baseChart" => chartAt S.model basePoint
local notation "b0" => baseChart basePoint

/-- The forward adapted chart, in base-first order, has derivative equal
to the tangent frame with its two factors interchanged. -/
private theorem localBetti_frame
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (hx : x ∈ a.chart.source) :
    HasMFDerivAt IX 𝓘(ℝ,S.model × W)
      (fun z => (baseChart (D.projection z),(a.chart z).1)) x
      (((ContinuousLinearMap.snd ℝ W S.model).prod (ContinuousLinearMap.fst ℝ W S.model)).comp
        ((a.tangentFrame hx).toContinuousLinearMap.restrictScalars ℝ)) := by
  let first := fun z : D.total.carrier => (a.chart z).1
  let A := (ContinuousLinearMap.fst ℂ W S.model).comp (a.tangentFrame hx).toContinuousLinearMap
  have chartD : HasMFDerivAt 𝓘(ℂ,D.total.model) (ModelWithCorners.prod 𝓘(ℂ,W) 𝓘(ℂ,S.model))
      a.chart x (a.tangentFrame hx).toContinuousLinearMap :=
    (a.holChart x hx).hasMFDerivAt
  have firstD : HasMFDerivAt 𝓘(ℂ,D.total.model) 𝓘(ℂ,W) first x A :=
    (hasMFDerivAt_fst (I := 𝓘(ℂ,W)) (I' := 𝓘(ℂ,S.model)) (a.chart x)).comp x chartD
  have firstReal := ChernConnection.mfderiv_real_of_holomorphic firstD.mdifferentiableAt
  rw [firstD.mfderiv] at firstReal
  have baseReal := (AdaptedFrames.Atlas.preferredChart_derivative (𝕜 := ℝ) basePoint).comp x
    (ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic x))
  have h := (baseReal.mdifferentiableAt.prodMk firstReal.mdifferentiableAt).hasMFDerivAt
  rw [baseReal.mdifferentiableAt.mfderiv_prod firstReal.mdifferentiableAt,
    baseReal.mfderiv, firstReal.mfderiv] at h
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  refine (congrArg (HasMFDerivAt IX (ModelWithCorners.prod IB 𝓘(ℝ,W))
    (fun z : D.total.carrier => (baseChart (D.projection z),(a.chart z).1)) x) ?_).mpr h
  apply ContinuousLinearMap.ext
  intro v
  exact Prod.ext (a.tangentFrame_snd hx v) rfl

/-- Chain rule for a local Betti chart in the actual adapted frame. -/
theorem localBetti_derivative
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (hx : x ∈ a.chart.source) (c : SmoothChartAt energy q transition field Z b0 y)
    {b : D.total.carrier → V} (hb : MDifferentiableAt IX IV b x)
    (anchor : q b0 y = (a.chart x).1)
    (transitionChart : Function.uncurry transition =ᶠ[𝓝 (b0,q b0 y)]
      fun p => b (a.chart.symm (p.2,(baseChart).symm p.1)))
    (w : W) (μ : S.model) :
    mfderiv IX IV b x ((a.tangentFrame hx).symm (w,μ)) =
      fderiv ℝ (Function.uncurry transition) (b0,q b0 y) (μ,w) := by
  let F := fun z : D.total.carrier => (baseChart (D.projection z),(a.chart z).1)
  have hF := localBetti_frame a hx
  have atX : F x = (b0,q b0 y) := Prod.ext rfl anchor.symm
  have hnear : Tendsto F (𝓝 x) (𝓝 (b0,q b0 y)) := by
    rw [← atX]
    exact hF.continuousAt.tendsto
  have eq : Function.uncurry transition ∘ F =ᶠ[𝓝 x] b := by
    filter_upwards [hnear.eventually transitionChart, a.chart.open_source.mem_nhds hx,
      (D.projection.holomorphic x).continuousAt
        ((baseChart).open_source.mem_nhds (mem_chart_source S.model basePoint))] with z hz ha hs
    change Function.uncurry transition (F z) = b z
    rw [hz]
    change b (a.chart.symm ((a.chart z).1,(baseChart).symm (baseChart (D.projection z)))) = b z
    rw [(baseChart).left_inv hs, ← a.adapted z ha, Prod.mk.eta, a.chart.left_inv ha]
  have ht : HasMFDerivAt 𝓘(ℝ,S.model × W) IV (Function.uncurry transition) (F x)
      (fderiv ℝ (Function.uncurry transition) (b0,q b0 y)) := by
    rw [atX]
    exact hasMFDerivAt_iff_hasFDerivAt.mpr
      (c.transition_smooth.differentiableAt (by simp)).hasFDerivAt
  have h := (hb.hasMFDerivAt.congr_of_eventuallyEq eq).mfderiv.symm.trans (ht.comp x hF).mfderiv
  refine (DFunLike.congr_fun h ((a.tangentFrame hx).symm (w,μ))).trans ?_
  change fderiv ℝ (Function.uncurry transition) (b0,q b0 y)
    ((a.tangentFrame hx ((a.tangentFrame hx).symm (w,μ))).2,
      (a.tangentFrame hx ((a.tangentFrame hx).symm (w,μ))).1) = _
  rw [(a.tangentFrame hx).apply_symm_apply]

/-- The fiber derivative of the local Betti coordinate recovers the
comparison on the original vertical tangent. -/
theorem localBetti_vertical
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (hx : x ∈ a.chart.source) (c : SmoothChartAt energy q transition field Z b0 y)
    {b : D.total.carrier → V} (hb : MDifferentiableAt IX IV b x)
    (anchor : q b0 y = (a.chart x).1)
    (transitionChart : Function.uncurry transition =ᶠ[𝓝 (b0,q b0 y)]
      fun p => b (a.chart.symm (p.2,(baseChart).symm p.1)))
    (v : TangentSequence.Vertical (E := D.total.model) (B := S.model) D.projection x) :
    mfderiv IX IV b x v.val = reconstructionFrame a hx c.comparison v := by
  let w := a.verticalFrame hx v
  have actual : (a.tangentFrame hx).symm (w,(0 : S.model)) = v.val := by
    apply (a.tangentFrame hx).injective
    rw [(a.tangentFrame hx).apply_symm_apply]
    exact Prod.ext rfl ((a.tangentFrame_snd hx v.val).trans v.property).symm
  have h := localBetti_derivative a hx c hb anchor transitionChart w 0
  rw [actual] at h
  have ht := c.transition_smooth.differentiableAt (by simp)
  have right := (ht.hasFDerivAt.comp (q b0 y)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) b0 (q b0 y))).fderiv
  change fderiv ℝ (transition b0) (q b0 y) = _ at right
  rw [c.vertical_derivative.fderiv] at right
  exact h.trans (DFunLike.congr_fun right.symm w)

/-- The real lift specified by the flat coefficient fixes the Betti
point to first order. -/
theorem localBetti_stationary
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (hx : x ∈ a.chart.source) (c : SmoothChartAt energy q transition field Z b0 y)
    {b : D.total.carrier → V} (hb : MDifferentiableAt IX IV b x)
    (anchor : q b0 y = (a.chart x).1)
    (transitionChart : Function.uncurry transition =ᶠ[𝓝 (b0,q b0 y)]
      fun p => b (a.chart.symm (p.2,(baseChart).symm p.1)))
    (μ : S.model) :
    mfderiv IX IV b x ((realLift a hx (flatCoefficient transition b0 (q b0 y) c.comparison)).val μ) = 0 := by
  let w := flatCoefficient transition b0 (q b0 y) c.comparison μ
  refine (localBetti_derivative a hx c hb anchor transitionChart w μ).trans ?_
  have ht := c.transition_smooth.differentiableAt (by simp)
  have left := (ht.hasFDerivAt.comp b0 (hasFDerivAt_prodMk_left (𝕜 := ℝ) b0 (q b0 y))).fderiv
  have right := (ht.hasFDerivAt.comp (q b0 y)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) b0 (q b0 y))).fderiv
  change fderiv ℝ (fun z => transition z (q b0 y)) b0 = _ at left
  change fderiv ℝ (transition b0) (q b0 y) = _ at right
  have h := c.flatCoefficient_eq μ
  rw [left,right] at h
  change fderiv ℝ (Function.uncurry transition) (b0,q b0 y) (μ,0) +
    fderiv ℝ (Function.uncurry transition) (b0,q b0 y) (0,w) = 0 at h
  rw [← map_add] at h
  simpa using! h

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
