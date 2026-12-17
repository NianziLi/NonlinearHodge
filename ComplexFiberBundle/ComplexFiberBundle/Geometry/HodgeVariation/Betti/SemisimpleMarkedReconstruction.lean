import ComplexFiberBundle.Geometry.PeriodMaps.MarkedGaussManin
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleAtlasReconstruction

/-! # Gauss–Manin reconstruction in the actual marked comparison -/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {x : D.total.carrier}
  {W V Y : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace Y] [ChartedSpace V Y]

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IP" => ModelWithCorners.prod IB 𝓘(ℝ,V)

local notation "basePoint" => D.projection x
local notation "baseChart" => chartAt S.model basePoint

/-- The fiber coordinate of the constant-Betti section in an adapted
Dolbeault chart, parametrized by the preferred base chart. -/
def markedSectionFiberCoordinate {x : D.total.carrier}
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (mark : Diffeomorph IX IP D.total.carrier (S.carrier × Y) ω) (b : S.model) : W :=
  (a.chart (markedBaseSection (E := D.total.model) (B := S.model) (V := V) mark x
    ((chartAt S.model (D.projection x)).symm b))).1

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
theorem markedSectionFiberCoordinate_at
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (mark : Diffeomorph IX IP D.total.carrier (S.carrier × Y) ω)
    (over : ∀ z, (mark z).1 = D.projection z) :
    markedSectionFiberCoordinate (S := S) (D := D) (x := x) a mark (baseChart basePoint) = (a.chart x).1 := by
  unfold markedSectionFiberCoordinate
  rw [(baseChart).left_inv (mem_chart_source S.model basePoint),markedBaseSection_through (E := D.total.model) (B := S.model) (V := V) mark over x]

set_option maxHeartbeats 2500000 in
/-- Its real derivative is the fiber component of the actual
Gauss–Manin lift in the adapted tangent chart. -/
theorem hasFDerivAt_markedSectionFiberCoordinate
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (mark : Diffeomorph IX IP D.total.carrier (S.carrier × Y) ω)
    (over : ∀ z, (mark z).1 = D.projection z)
    (hx : x ∈ a.chart.source) :
    HasFDerivAt (markedSectionFiberCoordinate (S := S) (D := D) (x := x) a mark)
      (((ContinuousLinearMap.fst ℝ W S.model).comp
        ((a.tangentFrame hx).toContinuousLinearMap.restrictScalars ℝ)).comp
          (mfderiv IB IX (markedBaseSection (E := D.total.model) (B := S.model) (V := V) mark x) basePoint))
      (baseChart basePoint) := by
  let sec := markedBaseSection (E := D.total.model) (B := S.model) (V := V) mark x
  have atX : sec basePoint = x := markedBaseSection_through (E := D.total.model) (B := S.model) (V := V) mark over x
  let first := fun z : D.total.carrier => (a.chart z).1
  let A := (ContinuousLinearMap.fst ℂ W S.model).comp (a.tangentFrame hx).toContinuousLinearMap
  have chartD : HasMFDerivAt 𝓘(ℂ,D.total.model) (ModelWithCorners.prod 𝓘(ℂ,W) 𝓘(ℂ,S.model))
      a.chart x (a.tangentFrame hx).toContinuousLinearMap :=
    (a.holChart x hx).hasMFDerivAt
  have firstD : HasMFDerivAt 𝓘(ℂ,D.total.model) 𝓘(ℂ,W) first x A :=
    (hasMFDerivAt_fst (I := 𝓘(ℂ,W)) (I' := 𝓘(ℂ,S.model)) (a.chart x)).comp x chartD
  have firstReal := ChernConnection.mfderiv_real_of_holomorphic firstD.mdifferentiableAt
  rw [firstD.mfderiv] at firstReal
  have h : HasMFDerivAt IX 𝓘(ℝ,W) first (sec basePoint) (A.restrictScalars ℝ) := by
    rwa [atX]
  have comp := h.comp basePoint (markedBaseSection_mdifferentiableAt (E := D.total.model) (B := S.model) (V := V) mark (by simp) x basePoint).hasMFDerivAt
  simpa only [markedSectionFiberCoordinate,sec,first,A,writtenInExtChartAt,mfld_simps]
    using! comp.2.hasFDerivAt (by simp)

section Reconstruction

variable {H K Z : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [AddCommGroup Z] [Module ℂ Z]
  {energy : S.model × V → ℝ} {q : S.model → H × K → W}
  {transition : S.model → W → V} {field : S.model → S.model → W → W} {y : H × K}

local notation "b0" => baseChart basePoint

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem fderiv_uncurry_components {s : S.model} {w : W}
    (d : DifferentiableAt ℝ (Function.uncurry transition) (s,w)) (μ : S.model) (v : W) :
    fderiv ℝ (Function.uncurry transition) (s,w) (μ,v) =
      fderiv ℝ (fun b => transition b w) s μ + fderiv ℝ (transition s) w v := by
  have left := (d.hasFDerivAt.comp s (hasFDerivAt_prodMk_left (𝕜 := ℝ) s w)).fderiv
  have right := (d.hasFDerivAt.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) s w)).fderiv
  change fderiv ℝ (fun b => transition b w) s = _ at left
  change fderiv ℝ (transition s) w = _ at right
  rw [left,right]
  change fderiv ℝ (Function.uncurry transition) (s,w) (μ,v) =
    fderiv ℝ (Function.uncurry transition) (s,w) (μ,0) +
      fderiv ℝ (Function.uncurry transition) (s,w) (0,v)
  rw [← map_add]
  simp

set_option maxHeartbeats 2500000 in
/-- The coefficient used in the semisimple reconstruction is the
coefficient of the marked Gauss–Manin lift when the chart change
takes the constant-Betti section to a constant fiber coordinate. -/
theorem markedGaussManinLift_eq_realLift
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (mark : Diffeomorph IX IP D.total.carrier (S.carrier × Y) ω)
    (over : ∀ z, (mark z).1 = D.projection z)
    (hx : x ∈ a.chart.source) (c : SmoothChartAt energy q transition field Z b0 y)
    (anchor : q b0 y = (a.chart x).1)
    (stationary : (fun b => transition b (markedSectionFiberCoordinate (S := S) (D := D) (x := x) a mark b))
      =ᶠ[𝓝 b0] fun _ => transition b0 (q b0 y)) :
    markedGaussManinLift (E := D.total.model) (B := S.model) (V := V) (n := ω) mark (by simp) over x (D.projection.holomorphic x) =
      realLift a hx (flatCoefficient transition b0 (q b0 y) c.comparison) := by
  let z := markedSectionFiberCoordinate (S := S) (D := D) (x := x) a mark
  let lift := markedGaussManinLift (E := D.total.model) (B := S.model) (V := V) (n := ω) mark (by simp) over x (D.projection.holomorphic x)
  let L := flatCoefficient transition b0 (q b0 y) c.comparison
  let dZ := ((ContinuousLinearMap.fst ℝ W S.model).comp
    ((a.tangentFrame hx).toContinuousLinearMap.restrictScalars ℝ)).comp
      (mfderiv IB IX (markedBaseSection (E := D.total.model) (B := S.model) (V := V) mark x) basePoint)
  have hd : HasFDerivAt z dZ b0 := hasFDerivAt_markedSectionFiberCoordinate a mark over hx
  have z0 : z b0 = q b0 y := (markedSectionFiberCoordinate_at a mark over).trans anchor.symm
  have ht := c.transition_smooth.differentiableAt (by simp)
  have pair := (hasFDerivAt_id b0).prodMk hd
  have dzero : ∀ μ, fderiv ℝ (Function.uncurry transition) (b0,q b0 y) (μ,dZ μ) = 0 := by
    have htd : HasFDerivAt (Function.uncurry transition)
        (fderiv ℝ (Function.uncurry transition) (b0,q b0 y)) (b0,z b0) := by rw [z0]; exact ht.hasFDerivAt
    have deriv := (htd.comp b0 pair).fderiv
    have vanishes := stationary.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (fun b => transition b (z b)) b0 = _ at deriv
    erw [fderiv_const] at vanishes
    intro μ
    exact DFunLike.congr_fun (deriv.symm.trans vanishes) μ
  have coeff (μ : S.model) : dZ μ = L μ := by
    have h := dzero μ
    rw [fderiv_uncurry_components ht] at h
    apply c.comparison.injective
    have eq := c.flatCoefficient_eq μ
    rw [c.vertical_derivative.fderiv] at h eq
    exact add_left_cancel (h.trans eq.symm)
  apply Subtype.ext
  apply LinearMap.ext
  intro μ
  apply (a.tangentFrame hx).injective
  have hcoords : a.tangentFrame hx (lift.val μ) = (L μ,μ) := by
    refine Prod.ext (coeff μ) ?_
    exact (a.tangentFrame_snd hx _).trans (lift.property μ)
  rw [hcoords]
  exact ((a.tangentFrame hx).apply_symm_apply (L μ,μ)).symm

omit [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K] in
/-- The transition read directly from the marked product is stationary
on the section of fixed Betti point. -/
theorem markedSection_stationary_of_transition_chart
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (mark : Diffeomorph IX IP D.total.carrier (S.carrier × Y) ω)
    (over : ∀ z, (mark z).1 = D.projection z)
    (hx : x ∈ a.chart.source)
    (anchor : q b0 y = (a.chart x).1)
    (transitionChart : Function.uncurry transition =ᶠ[𝓝 (b0,q b0 y)]
      fun p => chartAt V (mark x).2 (mark (a.chart.symm (p.2,(baseChart).symm p.1))).2) :
    (fun b => transition b (markedSectionFiberCoordinate (S := S) (D := D) (x := x) a mark b)) =ᶠ[𝓝 b0]
      fun _ => transition b0 (q b0 y) := by
  let z := markedSectionFiberCoordinate (S := S) (D := D) (x := x) a mark
  let sec := markedBaseSection (E := D.total.model) (B := S.model) (V := V) mark x
  let τ (b : S.model) := sec ((baseChart).symm b)
  have τ0 : τ b0 = x := by
    change sec ((baseChart).symm (baseChart basePoint)) = x
    rw [(baseChart).left_inv (mem_chart_source S.model basePoint)]
    exact markedBaseSection_through (E := D.total.model) (B := S.model) (V := V) mark over x
  have τcont : ContinuousAt τ b0 := by
    have cSec : ContinuousAt sec ((baseChart).symm b0) := by
      rw [(baseChart).left_inv (mem_chart_source S.model basePoint)]
      exact (markedBaseSection_mdifferentiableAt (E := D.total.model) (B := S.model) (V := V)
        mark (by simp) x basePoint).continuousAt
    exact cSec.comp ((baseChart).symm.continuousAt ((baseChart).map_source (mem_chart_source S.model basePoint)))
  have near : ∀ᶠ b in 𝓝 b0, τ b ∈ a.chart.source := by
    apply τcont.eventually
    rw [τ0]
    exact a.chart.open_source.mem_nhds hx
  have z0 : z b0 = q b0 y := (markedSectionFiberCoordinate_at a mark over).trans anchor.symm
  have pair : Tendsto (fun b => (b,z b)) (𝓝 b0) (𝓝 (b0,q b0 y)) := by
    rw [← z0]
    exact (continuousAt_id.prodMk
      ((a.chart.continuousAt (show τ b0 ∈ a.chart.source by rwa [τ0])).comp τcont).fst).tendsto
  have calcAt (b : S.model)
      (h : τ b ∈ a.chart.source) :
      a.chart.symm (z b,(baseChart).symm b) = τ b := by
    have bEq : (a.chart (τ b)).2 = (baseChart).symm b :=
      (a.adapted (τ b) h).trans (congrFun (markedBaseSection_projects (E := D.total.model) (B := S.model) (V := V) mark over x) ((baseChart).symm b))
    rw [← bEq]
    exact a.chart.left_inv h
  have evalAt (b : S.model) (h : τ b ∈ a.chart.source)
      (eq : transition b (z b) =
        chartAt V (mark x).2 (mark (a.chart.symm (z b,(baseChart).symm b))).2) :
      transition b (z b) = chartAt V (mark x).2 (mark x).2 := by
    rw [eq,calcAt b h]
    change chartAt V (mark x).2 (mark (mark.symm ((baseChart).symm b,(mark x).2))).2 = _
    rw [mark.apply_symm_apply]
  have atBase : transition b0 (q b0 y) = chartAt V (mark x).2 (mark x).2 := by
    rw [← z0]
    exact evalAt b0 (τ0.symm ▸ hx) ((pair.eventually transitionChart).self_of_nhds)
  filter_upwards [near,pair.eventually transitionChart] with b hb hChart
  exact (evalAt b hb hChart).trans atBase.symm

set_option maxHeartbeats 3000000 in
/-- The two reconstruction equations of the semisimple model on the
actual marked Gauss–Manin splitting. The chart identity identifies the
model's transition with the same marking used to form the splitting. -/
theorem markedGaussManinLift_reconstruction
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (mark : Diffeomorph IX IP D.total.carrier (S.carrier × Y) ω)
    (over : ∀ z, (mark z).1 = D.projection z)
    (hx : x ∈ a.chart.source) (c : SmoothChartAt energy q transition field Z b0 y)
    (anchor : q b0 y = (a.chart x).1)
    (transitionChart : Function.uncurry transition =ᶠ[𝓝 (b0,q b0 y)]
      fun p => chartAt V (mark x).2 (mark (a.chart.symm (p.2,(baseChart).symm p.1))).2)
    (hθ : ∀ μ, reconstructionFrame a hx c.comparison (verticalHiggs D x μ) = c.higgsTangent μ) :
    let flat := markedGaussManinLift (E := D.total.model) (B := S.model) (V := V) (n := ω)
      mark (by simp) over x (D.projection.holomorphic x)
    let L := flatCoefficient transition b0 (q b0 y) c.comparison
    let Lh : S.model →ₗ[ℝ] W :=
      ((2 : ℂ)⁻¹ • (LinearMap.id : W →ₗ[ℝ] W)).comp
        (L - (Complex.I • (LinearMap.id : W →ₗ[ℝ] W)).comp
          (L.comp (Complex.I • (LinearMap.id : S.model →ₗ[ℝ] S.model))))
    let e := reconstructionFrame a hx c.comparison
    let A := transportEnd e c.A.toLinearMap
    let B := transportEnd e c.B.toLinearMap
    let symplectic := reconstructedSymplecticLift a hx c flat
    let d := Splittings.difference symplectic flat
    (∀ μ, Splittings.difference (realLift a hx Lh) flat μ = Complex.I • A (verticalHiggs D x μ)) ∧
    (∀ μ, c.IsSymplecticCorrection μ (e (d μ))) ∧
    (∀ μ, verticalHiggs D x μ = (2 * Real.sqrt 2)⁻¹ • HitchinTwist.twist A B (d μ)) ∧
    ∀ L', (∀ μ, c.IsSymplecticCorrection μ (e (Splittings.difference L' flat μ))) → L' = symplectic := by
  intro flat L Lh e A B symplectic d
  have stationary := markedSection_stationary_of_transition_chart a mark over hx anchor transitionChart
  have flatEq : flat = realLift a hx L := markedGaussManinLift_eq_realLift a mark over hx c anchor stationary
  refine ⟨fun μ => ?_,reconstructedSymplecticLift_spec a hx c flat hθ⟩
  rw [flatEq]
  exact dbar_lift_difference a hx c μ (hθ μ)

set_option maxHeartbeats 3200000 in
/-- On the native vertical tangent the derivative of the marking is
the comparison map used by the semisimple reconstruction. -/
theorem markedDerivative_vertical
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (mark : Diffeomorph IX IP D.total.carrier (S.carrier × Y) ω)
    (over : ∀ z, (mark z).1 = D.projection z)
    (hx : x ∈ a.chart.source) (c : SmoothChartAt energy q transition field Z b0 y)
    (anchor : q b0 y = (a.chart x).1)
    (transitionChart : Function.uncurry transition =ᶠ[𝓝 (b0,q b0 y)]
      fun p => chartAt V (mark x).2 (mark (a.chart.symm (p.2,(baseChart).symm p.1))).2)
    (v : TangentSequence.Vertical (E := D.total.model) (B := S.model) D.projection x) :
    mfderiv IX IP mark x v.val = (0,reconstructionFrame a hx c.comparison v) := by
  apply Prod.ext
  · exact (markedDerivative_projects mark (by simp) over x (D.projection.holomorphic x) v.val).trans v.property
  let w0 := q b0 y
  let point (w : W) := a.chart.symm (w,basePoint)
  let e := a.tangentFrame hx
  have slice_eq : (w0,basePoint) = a.chart x := Prod.ext anchor (a.adapted x hx).symm
  have center : point w0 = x := by
    change a.chart.symm (w0,basePoint) = x
    rw [slice_eq,a.chart.left_inv hx]
  letI : ChartedSpace (W × S.model) (W × S.carrier) :=
    inferInstanceAs (ChartedSpace (ModelProd W S.model) (W × S.carrier))
  have invHol : MDifferentiableAt 𝓘(ℂ,W × S.model) 𝓘(ℂ,D.total.model) a.chart.symm (w0,basePoint) := by
    rw [slice_eq,modelWithCornersSelf_prod]
    exact a.holInverse (a.chart x) (a.chart.map_source hx)
  have invDeriv : mfderiv 𝓘(ℂ,W × S.model) 𝓘(ℂ,D.total.model) a.chart.symm (w0,basePoint) =
      e.symm.toContinuousLinearMap := by
    rw [slice_eq,modelWithCornersSelf_prod]
    rfl
  have invReal := ChernConnection.mfderiv_real_of_holomorphic invHol
  rw [invDeriv] at invReal
  let L := (e.symm.toContinuousLinearMap.restrictScalars ℝ).comp (ContinuousLinearMap.inl ℝ W S.model)
  have hSlice : HasMFDerivAt 𝓘(ℝ,W) 𝓘(ℝ,W × S.model) (fun w => (w,basePoint)) w0
      (ContinuousLinearMap.inl ℝ W S.model) := by
    rw [modelWithCornersSelf_prod]
    have md : MDifferentiableAt 𝓘(ℝ,W) (ModelWithCorners.prod 𝓘(ℝ,W) IB) (fun w => (w,basePoint)) w0 :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have h := md.hasMFDerivAt
    rw [mfderiv_prod_left] at h
    exact h
  have hPoint : HasMFDerivAt 𝓘(ℝ,W) IX point w0 L := invReal.comp w0 hSlice
  let G := fun z : D.total.carrier => chartAt V (mark x).2 (mark z).2
  let dMark := mfderiv IX IP mark x
  let second := (ContinuousLinearMap.snd ℝ S.model V).comp dMark
  have hMarkSnd : HasMFDerivAt IX 𝓘(ℝ,V) (Prod.snd ∘ mark) x second :=
    (hasMFDerivAt_snd (I := IB) (I' := 𝓘(ℝ,V)) (mark x)).comp x
      (mark.mdifferentiable (by simp) x).hasMFDerivAt
  have hG : HasMFDerivAt IX 𝓘(ℝ,V) G x second := by
    have h := (AdaptedFrames.Atlas.preferredChart_derivative (𝕜 := ℝ) (mark x).2).comp x hMarkSnd
    simpa only [ContinuousLinearMap.id_comp] using! h
  have hGAt : HasMFDerivAt IX 𝓘(ℝ,V) G (point w0) second := by rwa [center]
  have deriv : HasFDerivAt (G ∘ point) (second.comp L) w0 :=
    hasMFDerivAt_iff_hasFDerivAt.mp (hGAt.comp w0 hPoint)
  have nearSlice : Tendsto (fun w : W => (b0,w)) (𝓝 w0) (𝓝 (b0,q b0 y)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have agree : transition b0 =ᶠ[𝓝 w0] G ∘ point := by
    filter_upwards [nearSlice.eventually transitionChart] with w eq
    change transition b0 w = chartAt V (mark x).2 (mark (a.chart.symm (w,(baseChart).symm b0))).2 at eq
    rw [(baseChart).left_inv (mem_chart_source S.model basePoint)] at eq
    exact eq
  have hp := c.vertical_derivative.fderiv.symm.trans (agree.fderiv_eq.trans deriv.fderiv)
  let w := a.verticalFrame hx v
  have actual : L w = v.val := by
    apply e.injective
    change e (e.symm (w,0)) = e v.val
    rw [e.apply_symm_apply]
    exact Prod.ext rfl ((a.tangentFrame_snd hx v.val).trans v.property).symm
  have applied := DFunLike.congr_fun hp w
  change c.comparison w = (dMark (L w)).2 at applied
  rw [actual] at applied
  exact applied.symm

end Reconstruction

end NonlinearHodge.PaperGeometry.SemisimpleEnergy