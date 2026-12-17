import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleMarkedReconstruction
import ComplexFiberBundle.Geometry.Energy.EnergyLeviCoordinateChange

/-! # The symplectic lift in overlapping marked charts -/

noncomputable section

open Filter
open scoped ContDiff Manifold Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section Reconstruction

universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {x : D.total.carrier}
  {W V Y H K Z : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [AddCommGroup Z] [Module ℂ Z]

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,S.model) 𝓘(ℝ,V)
local notation "basePoint" => D.projection x
local notation "baseChart" => chartAt S.model basePoint
local notation "b0" => baseChart basePoint

variable {energy : S.model × V → ℝ} {q : S.model → H × K → W}
  {transition : S.model → W → V} {field : S.model → S.model → W → W} {y : H × K}

set_option maxHeartbeats 2800000 in
/-- The intrinsic reconstruction gives exactly the energy-orthogonal
horizontal vector under the derivative of the actual marking. -/
theorem markedReconstructedSymplecticLift_coordinates
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (mark : Diffeomorph IX IP D.total.carrier (S.carrier × Y) ω)
    (over : ∀ z, (mark z).1 = D.projection z)
    (hx : x ∈ a.chart.source) (c : SmoothChartAt energy q transition field Z b0 y)
    (anchor : q b0 y = (a.chart x).1)
    (transitionChart : Function.uncurry transition =ᶠ[𝓝 (b0,q b0 y)]
      fun p => chartAt V (mark x).2 (mark (a.chart.symm (p.2,(baseChart).symm p.1))).2)
    (hθ : ∀ μ, reconstructionFrame a hx c.comparison (verticalHiggs D x μ) = c.higgsTangent μ)
    (μ : S.model) :
    let flat := markedGaussManinLift (E := D.total.model) (B := S.model) (V := V) (n := ω)
      mark (by simp) over x (D.projection.holomorphic x)
    let L := reconstructedSymplecticLift a hx c flat
    mfderiv IX IP mark x (L.val μ) =
      RelativeSymplectic.horizontalLift c.energyForm c.energyForm_nondegenerate μ := by
  intro flat L
  let e := reconstructionFrame a hx c.comparison
  let d := Splittings.difference L flat μ
  have eq : L.val μ = flat.val μ - d.val := by
    change L.val μ = flat.val μ - (flat.val μ - L.val μ)
    exact (sub_sub_cancel _ _).symm
  have dEq : e d = (2 * Real.sqrt 2) • HitchinTwist.inverse c.A.toLinearMap c.B.toLinearMap (c.higgsTangent μ) :=
    (c.symplectic_correction_iff μ (e d)).mp ((reconstructedSymplecticLift_spec a hx c flat hθ).1 μ)
  have flatCoord : mfderiv IX IP mark x (flat.val μ) = (μ,0) :=
    markedGaussManinLift_coordinates mark (by simp) over x (D.projection.holomorphic x) μ
  have varCoord : mfderiv IX IP mark x d.val = (0,e d) :=
    markedDerivative_vertical a mark over hx c anchor transitionChart d
  erw [eq,map_sub,flatCoord,varCoord,c.energyHorizontalLift_eq,dEq]
  exact Prod.ext (sub_zero _) (zero_sub _)

end Reconstruction

section Overlap

variable {B E V V' : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

/-- The two native splittings computed from overlapping marked energy
charts coincide. The overlap identifies the derivatives of the two
markings, preserves the base component, and intertwines the complex
structures and energy functions on a neighborhood. -/
theorem reconstructedSplittings_eq_of_energyChartChange
    {p : E →ₗ[ℝ] B} (L₁ L₂ : Splittings.Splitting p)
    (m₁ : E ≃L[ℝ] (B × V)) (m₂ : E ≃L[ℝ] (B × V'))
    {g : B × V → B × V'} {z : B × V}
    {E₁ : B × V → ℝ} {E₂ : B × V' → ℝ}
    (I₁ I₂ : B →L[ℝ] B) (A₁ : V → V →L[ℝ] V) (A₂ : V' → V' →L[ℝ] V')
    (hg : ContDiffAt ℝ 2 g z) (hE₂ : ContDiffAt ℝ 2 E₂ (g z))
    (hA₂ : DifferentiableAt ℝ A₂ (g z).2)
    (energy : E₁ =ᶠ[𝓝 z] E₂ ∘ g)
    (holomorphic : ∀ᶠ q in 𝓝 z, ∀ a,
      fderiv ℝ g q ((I₁.prodMap (A₁ q.2)) a) =
        (I₂.prodMap (A₂ (g q).2)) (fderiv ℝ g q a))
    (transition : ∀ u, m₂ u = fderiv ℝ g z (m₁ u))
    (over₁ : ∀ u, (m₁ u).1 = p u) (over₂ : ∀ u, (m₂ u).1 = p u)
    (n₁ : RelativeSymplectic.FiberNondegenerate (energyLeviTwoForm E₁ I₁ A₁ z))
    (n₂ : RelativeSymplectic.FiberNondegenerate (energyLeviTwoForm E₂ I₂ A₂ (g z)))
    (lift₁ : ∀ b, m₁ (L₁.val b) = RelativeSymplectic.horizontalLift (energyLeviTwoForm E₁ I₁ A₁ z) n₁ b)
    (lift₂ : ∀ b, m₂ (L₂.val b) = RelativeSymplectic.horizontalLift (energyLeviTwoForm E₂ I₂ A₂ (g z)) n₂ b) :
    L₁ = L₂ := by
  let t := m₁.symm.trans m₂
  have deriv (u : B × V) : t u = fderiv ℝ g z u := by
    change m₂ (m₁.symm u) = _
    rw [transition,m₁.apply_symm_apply]
  have proj (u : B × V) : (t u).1 = (ContinuousLinearEquiv.refl ℝ B) u.1 := by
    change (m₂ (m₁.symm u)).1 = u.1
    rw [over₂,← over₁,m₁.apply_symm_apply]
  have forms (u v : B × V) : energyLeviTwoForm E₁ I₁ A₁ z u v =
      energyLeviTwoForm E₂ I₂ A₂ (g z) (t u) (t v) := by
    rw [deriv,deriv]
    exact energyLeviTwoForm_changeCoordinates I₁ A₁ I₂ A₂ hg hE₂ hA₂ energy holomorphic u v
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  apply m₂.injective
  have commute (u : E) : t (m₁ u) = m₂ u := by
    change m₂ (m₁.symm (m₁ u)) = m₂ u
    rw [m₁.symm_apply_apply]
  rw [← commute (L₁.val b),lift₁,lift₂]
  exact RelativeSymplectic.horizontalLift_changeCoordinates t (ContinuousLinearEquiv.refl ℝ B)
    proj _ _ n₁ n₂ forms b

end Overlap

section MarkedOverlap

variable {E B V V' X S Y Y' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y] [TopologicalSpace Y'] [ChartedSpace V' Y']

local notation "IX" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod IB 𝓘(ℝ,V)
local notation "IP'" => ModelWithCorners.prod IB 𝓘(ℝ,V')

/-- Centered product coordinates of a marking, with the preferred
charts on the base and the Betti factor. -/
def markedProductCoordinates (m : Diffeomorph IX IP X (S × Y) ω) (x : X) : X → B × V :=
  letI : ChartedSpace (B × V) (S × Y) := inferInstanceAs (ChartedSpace (ModelProd B V) (S × Y))
  chartAt (B × V) (m x) ∘ m

omit [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] in
/-- The preferred product chart differentiates to the identity at its
center, so the derivative of the coordinate map is the marked tangent map. -/
theorem hasMFDerivAt_markedProductCoordinates (m : Diffeomorph IX IP X (S × Y) ω) (x : X) :
    HasMFDerivAt IX 𝓘(ℝ,B × V) (markedProductCoordinates m x) x (mfderiv IX IP m x) := by
  letI : ChartedSpace (B × V) (S × Y) := inferInstanceAs (ChartedSpace (ModelProd B V) (S × Y))
  have hm : HasMFDerivAt IX 𝓘(ℝ,B × V) (m : X → S × Y) x (mfderiv IX IP m x) := by
    simpa only [modelWithCornersSelf_prod] using! (m.mdifferentiable (by simp) x).hasMFDerivAt
  have h := (AdaptedFrames.Atlas.preferredChart_derivative (𝕜 := ℝ) (T := B × V) (m x)).comp x hm
  simpa only [markedProductCoordinates,ContinuousLinearMap.id_comp] using! h

omit [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
/-- On a germ of overlap the derivative of the transition identifies
the two actual marked tangent maps. -/
theorem markedDerivative_eq_of_coordinate_germ
    (m₁ : Diffeomorph IX IP X (S × Y) ω) (m₂ : Diffeomorph IX IP' X (S × Y') ω)
    (x : X) {g : B × V → B × V'} (hg : DifferentiableAt ℝ g (markedProductCoordinates m₁ x x))
    (overlap : markedProductCoordinates m₂ x =ᶠ[𝓝 x] g ∘ markedProductCoordinates m₁ x) (u : E) :
    mfderiv IX IP' m₂ x u = fderiv ℝ g (markedProductCoordinates m₁ x x) (mfderiv IX IP m₁ x u) := by
  have h := hg.hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_markedProductCoordinates m₁ x)
  have eq := (hasMFDerivAt_markedProductCoordinates m₂ x).mfderiv.symm.trans
    (overlap.mfderiv_eq.trans h.mfderiv)
  exact DFunLike.congr_fun eq u

set_option maxHeartbeats 2600000 in
/-- The reconstructed symplectic splittings from two marked charts
agree on the original tangent space, with compatibility checked on
the coordinate germ of the actual marking. -/
theorem reconstructedSplittings_eq_of_markedEnergyOverlap
    {f : X → S} (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x)
    (m₁ : Diffeomorph IX IP X (S × Y) ω) (m₂ : Diffeomorph IX IP' X (S × Y') ω)
    (over₁ : ∀ z, (m₁ z).1 = f z) (over₂ : ∀ z, (m₂ z).1 = f z)
    (L₁ L₂ : Splittings.Splitting ((TangentSequence.projection (E := E) (B := B) f x).restrictScalars ℝ))
    {g : B × V → B × V'} {E₁ : B × V → ℝ} {E₂ : B × V' → ℝ}
    (I₁ I₂ : B →L[ℝ] B) (A₁ : V → V →L[ℝ] V) (A₂ : V' → V' →L[ℝ] V')
    (hg : ContDiffAt ℝ 2 g (markedProductCoordinates m₁ x x))
    (overlap : markedProductCoordinates m₂ x =ᶠ[𝓝 x] g ∘ markedProductCoordinates m₁ x)
    (hE₂ : ContDiffAt ℝ 2 E₂ (markedProductCoordinates m₂ x x))
    (hA₂ : DifferentiableAt ℝ A₂ (markedProductCoordinates m₂ x x).2)
    (energy : E₁ =ᶠ[𝓝 (markedProductCoordinates m₁ x x)] E₂ ∘ g)
    (holomorphic : ∀ᶠ q in 𝓝 (markedProductCoordinates m₁ x x), ∀ a,
      fderiv ℝ g q ((I₁.prodMap (A₁ q.2)) a) =
        (I₂.prodMap (A₂ (g q).2)) (fderiv ℝ g q a))
    (n₁ : RelativeSymplectic.FiberNondegenerate (energyLeviTwoForm E₁ I₁ A₁ (markedProductCoordinates m₁ x x)))
    (n₂ : RelativeSymplectic.FiberNondegenerate (energyLeviTwoForm E₂ I₂ A₂ (markedProductCoordinates m₂ x x)))
    (lift₁ : ∀ b, mfderiv IX IP m₁ x (L₁.val b) =
      RelativeSymplectic.horizontalLift (energyLeviTwoForm E₁ I₁ A₁ (markedProductCoordinates m₁ x x)) n₁ b)
    (lift₂ : ∀ b, mfderiv IX IP' m₂ x (L₂.val b) =
      RelativeSymplectic.horizontalLift (energyLeviTwoForm E₂ I₂ A₂ (markedProductCoordinates m₂ x x)) n₂ b) :
    L₁ = L₂ := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let d₁ : E →L[ℝ] (B × V) := mfderiv IX IP m₁ x
  let d₂ : E →L[ℝ] (B × V') := mfderiv IX IP' m₂ x
  let e₁ := (LinearEquiv.ofBijective d₁.toLinearMap (markedDerivative_bijective m₁ (by simp) x)).toContinuousLinearEquiv
  let e₂ := (LinearEquiv.ofBijective d₂.toLinearMap (markedDerivative_bijective m₂ (by simp) x)).toContinuousLinearEquiv
  have atX : markedProductCoordinates m₂ x x = g (markedProductCoordinates m₁ x x) := overlap.self_of_nhds
  have n₂' : RelativeSymplectic.FiberNondegenerate
      (energyLeviTwoForm E₂ I₂ A₂ (g (markedProductCoordinates m₁ x x))) := atX ▸ n₂
  have lift₂' (b : B) : d₂ (L₂.val b) =
      RelativeSymplectic.horizontalLift (energyLeviTwoForm E₂ I₂ A₂ (g (markedProductCoordinates m₁ x x))) n₂' b := by
    simpa only [← atX] using! lift₂ b
  exact reconstructedSplittings_eq_of_energyChartChange L₁ L₂ e₁ e₂ I₁ I₂ A₁ A₂ hg
    (atX ▸ hE₂) (atX ▸ hA₂) energy holomorphic
    (markedDerivative_eq_of_coordinate_germ m₁ m₂ x (hg.differentiableAt (by norm_num)) overlap)
    (markedDerivative_projects m₁ (by simp) over₁ x hf)
    (markedDerivative_projects m₂ (by simp) over₂ x hf)
    n₁ n₂' lift₁ lift₂'

end MarkedOverlap

section Center

universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {x : D.total.carrier}
  {W V Y H K : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace Y] [ChartedSpace V Y]
  {q : S.model → H × K → W} {transition : S.model → W → V} {y : H × K}

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,S.model) 𝓘(ℝ,V)
local notation "basePoint" => D.projection x
local notation "baseChart" => chartAt S.model basePoint
local notation "b0" => baseChart basePoint

/-- The center used by the reconstructed energy form is the center of
the actual product chart on which the overlap is tested. -/
theorem markedProductCoordinates_center_eq
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (m : Diffeomorph IX IP D.total.carrier (S.carrier × Y) ω)
    (over : ∀ z, (m z).1 = D.projection z) (hx : x ∈ a.chart.source)
    (anchor : q b0 y = (a.chart x).1)
    (transitionChart : Function.uncurry transition =ᶠ[𝓝 (b0,q b0 y)]
      fun p => chartAt V (m x).2 (m (a.chart.symm (p.2,(baseChart).symm p.1))).2) :
    markedProductCoordinates m x x = (b0,transition b0 (q b0 y)) := by
  apply Prod.ext
  · change chartAt S.model (m x).1 (m x).1 = _
    rw [over]
  · change chartAt V (m x).2 (m x).2 = _
    have h := transitionChart.self_of_nhds
    change transition b0 (q b0 y) =
      chartAt V (m x).2 (m (a.chart.symm (q b0 y,(baseChart).symm b0))).2 at h
    have center : a.chart.symm (q b0 y,(baseChart).symm b0) = x := by
      rw [anchor,(baseChart).left_inv (mem_chart_source S.model basePoint)]
      have pair : ((a.chart x).1,basePoint) = a.chart x := Prod.ext rfl (a.adapted x hx).symm
      rw [pair,a.chart.left_inv hx]
    rw [center] at h
    exact h.symm

end Center

end NonlinearHodge.PaperGeometry.SemisimpleEnergy