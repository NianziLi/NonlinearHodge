import ComplexFiberBundle.Geometry.Mabuchi.CartanAxisLift
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.FixedMetric
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]


open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.LieChart
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
variable {J E : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {P : LieChart J E}


open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
  {a : AlbaneseMap n Y V T}
open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives



open MeasureTheory InducedOrbit PotentialConnection
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
theorem eqPoissonGradient (he : Kahler om) (u : Scalar n Y)
    (Z : Patch n Y → Coord n → Coord n)
    (hg : ∀ c, ∀ z ∈ c.dom, ∀ v, om c z (Z c z) (Complex.I • v) =
      fderiv ℝ (u.val ∘ c.param) z v) (p : Patch n Y) (z : Coord n) (hz : z ∈ p.dom) :
    (poissonGrad he u).val p z = Z p z := by
  rw [poissonGrad_in_patch he u p z hz]
  by_contra h
  let w := poissonGradientIn om u.val p z - Z p z
  have hw : w ≠ 0 := sub_ne_zero.mpr h
  have hp := ((he.1 p).2.2 z hz).2.2.1 w hw
  have hq : om p z (poissonGradientIn om u.val p z) (Complex.I • w) =
      fderiv ℝ (u.val ∘ p.param) z w :=
    (kahlerGradientIn_spec ((he.1 p).2.2 z hz).2.2.1
      (fderiv ℝ (u.val ∘ p.param) z)).2 w
  have heq : om p z w (Complex.I • w) = 0 := by
    change om p z (poissonGradientIn om u.val p z - Z p z) (Complex.I • w) = 0
    rw [map_sub,sub_apply,hq,hg p z hz w,sub_self]
  exact hp.ne' heq

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
theorem holPoissonGradient (he : Kahler om) (u : Scalar n Y)
    (Z : Patch n Y → Coord n → Coord n)
    (hg : ∀ c, ∀ z ∈ c.dom, ∀ v, om c z (Z c z) (Complex.I • v) =
      fderiv ℝ (u.val ∘ c.param) z v)
    (hhol : ∀ p : Patch n Y, ContDiffOn ℂ ∞ (Z p) p.dom) :
    ∀ p : Patch n Y, ContDiffOn ℂ ∞ ((poissonGrad he u).val p) p.dom :=
  fun p => (hhol p).congr (fun z hz => eqPoissonGradient he u Z hg p z hz)


/-- Transport a Hamiltonian field by the inverse action. Its potential
is transported by the same map, as is seen on every moved patch. -/
theorem gradientInOriginalFrame (W : HolAction P n Y) (g : J)
    (he : Kahler (W.orbit om g)) (u : Scalar n Y)
    (hgrad : ∀ p : Patch n Y, ContDiffOn ℂ ∞ ((poissonGrad he u).val p) p.dom) :
    ∃ U : hamiltonians om, ∀ p : Patch n Y, ∀ z ∈ p.dom,
      om p z (patchField U.val p z) = fderiv ℝ (u.val ∘ (W.back g⁻¹).e ∘ p.param) z := by
  obtain ⟨Z,hZ,_⟩ := field_of_patches _ (poissonGrad he u).property.1 hgrad
  let X := (-Complex.I) • Z
  let k := W.back g⁻¹
  have hx (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
      W.orbit om g c z (patchField X c z) = fderiv ℝ (u.val ∘ c.param) z := by
    apply ContinuousLinearMap.ext
    intro v
    have h := ((he.1 c).2.2 z hz).2.1 (patchField Z c z) (Complex.I • v)
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at h
    dsimp only [X]
    rw [patch_csmul,neg_smul,map_neg,neg_apply,h,hZ c z hz,poissonGrad_in_patch he u c z hz]
    exact (kahlerGradientIn_spec ((he.1 c).2.2 z hz).2.2.1
      (fderiv ℝ (u.val ∘ c.param) z)).2 v
  have hi : pull k (W.orbit om g) = om := by
    rw [← W.orbit_mul,inv_mul_cancel,W.orbit_one]
  have hf (p : Patch n Y) (z : Coord n) (hz : z ∈ p.dom) :
      om p z (patchField (pullField k X) p z) =
        fderiv ℝ (u.val ∘ k.e ∘ p.param) z := by
    rw [pullField_patch k X p z hz]
    have heq := hx (move k p) z hz
    change pull k (W.orbit om g) p z _ = _ at heq
    rw [hi] at heq
    exact heq
  have hu : SmoothPotential (n := n) (u.val ∘ k.e) :=
    ⟨u.property.1.comp k.e.continuous,fun c z hz =>
      (u.property.2 (move k c) z hz).contDiffWithinAt⟩
  exact ⟨⟨_,(mem_hamiltonians _).mpr ⟨u.val ∘ k.e,hu,fun p z hz => (hf p z hz).symm⟩⟩,hf⟩

theorem axisHamiltonianDerivative (W : HolAction P n Y) (g : J)
    (hr : RealizesHamiltonians W om) (M : MomentMap W om)
    (he : Kahler (W.orbit om g)) (u : Scalar n Y)
    (hgrad : ∀ p : Patch n Y, ContDiffOn ℂ ∞ ((poissonGrad he u).val p) p.dom) :
    ∃ ξ : P.lie (W.stabilizer om), ∀ c : Patch n Y, ∀ z ∈ c.dom, ∀ v,
      fderiv ℝ (M.H ξ ∘ (W.back g).e ∘ c.param) z v =
        -fderiv ℝ (u.val ∘ c.param) z v := by
  obtain ⟨U,hU⟩ := gradientInOriginalFrame W g he u hgrad
  obtain ⟨ξ,hξ⟩ := hr U
  refine ⟨ξ,?_⟩
  intro c z hz v
  let p := move (W.back g) c
  have eq : (u.val ∘ (W.back g⁻¹).e ∘ p.param) = u.val ∘ c.param := by
    funext t
    change u.val ((W.back g⁻¹).e ((W.back g).e (c.param t))) = _
    rw [← W.mul,mul_inv_cancel,W.one]
    rfl
  have hm := M.hamiltonian ξ p z hz v
  rw [hξ p z hz,hU p z hz,eq] at hm
  exact hm

variable [ConnectedSpace Y]

/-- A normalized potential is fixed by its first derivatives on chart
domains. The differential equality is local in every chart. -/
theorem normalizedByFirstDerivative (ho : Kahler om) {f g : Y → ℝ}
    (hf : SmoothPotential (n := n) f) (hg : SmoothPotential (n := n) g)
    (hf₀ : (∫ y, f y ∂volumeOf om) = 0) (hg₀ : (∫ y, g y ∂volumeOf om) = 0)
    (h : ∀ c : Patch n Y, ∀ z ∈ c.dom, ∀ v,
      fderiv ℝ (f ∘ c.param) z v = fderiv ℝ (g ∘ c.param) z v) : f = g := by
  refine normalizedPotential_unique ho f g hf hg hf₀ hg₀ ?_
  intro c z hz v w
  have he : fderiv ℝ (f ∘ c.param) =ᶠ[𝓝 z] fderiv ℝ (g ∘ c.param) := by
    filter_upwards [c.openDom.eventually_mem hz] with t ht
    exact ContinuousLinearMap.ext (h c t ht)
  unfold ddc
  rw [he.fderiv_eq]

variable (W : HolAction P n Y) (ho : Kahler om)
    (hr : RealizesHamiltonians W om) (R : P.RealForm (W.stabilizer om)) (M : MomentMap W om)

include hr ho in
/-- In the convention for the parallel-velocity equation, the initial
potential is half the translated moment potential. -/
theorem halfMomentVelocity (g : J) (he : Kahler (W.orbit om g)) (u : Scalar n Y)
    (hu : (∫ y, u.val y ∂volumeOf (W.orbit om g)) = 0)
    (hgrad : ∀ p : Patch n Y, ContDiffOn ℂ ∞ ((poissonGrad he u).val p) p.dom) :
    ∃ ξ : P.lie (W.stabilizer om), u.val = fun y =>
      (1 / 2 : ℝ) * M.potential R (P.axisMap (W.stabilizer om) ξ) ((W.back g).e y) := by
  obtain ⟨ξ,hξ⟩ := axisHamiltonianDerivative W g hr M he u hgrad
  let X := P.axisMap (W.stabilizer om) ξ
  let f := M.potential R X
  have hf : SmoothPotential (n := n) f := M.potential_smooth R X
  have hf₀ : (∫ y, f ((W.back g).e y) ∂volumeOf (W.orbit om g)) = 0 :=
    (integral_move (W.back g) om hf.1).trans (M.tangent_normalized R ho X)
  refine ⟨ξ,normalizedByFirstDerivative he
    ⟨u.property.1,fun p z hz => (u.property.2 p z hz).contDiffWithinAt⟩
    ⟨continuous_const.mul (hf.1.comp (W.back g).e.continuous),
      fun p => contDiffOn_const.mul (hf.2 (move (W.back g) p))⟩ hu ?_ ?_⟩
  · rw [integral_const_mul,hf₀,mul_zero]
  intro c z hz v
  have hd : DifferentiableAt ℝ (M.H ξ ∘ (W.back g).e ∘ c.param) z :=
    (((M.smooth ξ).2 (move (W.back g) c)).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt
      (by simp)
  let b := meanValue om (M.H ξ)
  have eq : (fun y => (1 / 2 : ℝ) * M.potential R (P.axisMap (W.stabilizer om) ξ)
      ((W.back g).e y)) = fun y => b - M.H ξ ((W.back g).e y) := by
    funext y
    change (1 / 2 : ℝ) * M.potential R (Complex.I • (ξ : E)) _ = _
    rw [MomentMap.potential,LieChart.imaginary_axis]
    dsimp only [b]
    ring
  rw [eq]
  have hd' : HasFDerivAt ((fun y => b - M.H ξ ((W.back g).e y)) ∘ c.param)
      (-fderiv ℝ (M.H ξ ∘ (W.back g).e ∘ c.param) z) z := hd.hasFDerivAt.const_sub b
  rw [hd'.fderiv,neg_apply,hξ c z hz v,neg_neg]

include hr ho in
/-- In full ddc units every centered holomorphic gradient potential at
a translated point is the differential of a genuine imaginary axis. -/
theorem fullMomentVelocity (g : J) (he : Kahler (W.orbit om g)) (u : Scalar n Y)
    (hu : (∫ y, u.val y ∂volumeOf (W.orbit om g)) = 0)
    (hgrad : ∀ p : Patch n Y, ContDiffOn ℂ ∞ ((poissonGrad he u).val p) p.dom) :
    ∃ ξ : P.lie (W.stabilizer om), ∀ y,
      u.val y = M.potential R (P.axisMap (W.stabilizer om) ξ) ((W.back g).e y) := by
  obtain ⟨ξ,hξ⟩ := halfMomentVelocity W ho hr R M g he u hu hgrad
  refine ⟨(1 / 2 : ℝ) • ξ,fun y => ?_⟩
  rw [hξ]
  change _ = M.tangent R ho (P.axisMap (W.stabilizer om) ((1 / 2 : ℝ) • ξ)) ((W.back g).e y)
  rw [map_smul,map_smul]
  rfl

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
