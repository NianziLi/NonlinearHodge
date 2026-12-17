import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring

open scoped ContinuousMap

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

/-- Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32, line 2851.
For the uniqueness of a marked curve isomorphism, forget smoothness in
both marking isotopies. Concatenating the first with the reverse of the
second and changing coordinates gives a homotopy of the graph of k⁻¹ ∘ h
to the diagonal, with the first coordinate fixed throughout. -/
theorem comparisonGraphHomotopicDiagonal
    {S X Z : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Z]
    (m : S ≃ₜ X) (n : C(S, Z)) (h k : X ≃ₜ Z)
    (hh : ContinuousMap.Homotopic
      (⟨fun s => h (m s), h.continuous.comp m.continuous⟩ : C(S, Z)) n)
    (hk : ContinuousMap.Homotopic
      (⟨fun s => k (m s), k.continuous.comp m.continuous⟩ : C(S, Z)) n) :
    ContinuousMap.Homotopic
      (⟨fun x => (x, k.symm (h x)),
        continuous_id.prodMk (k.symm.continuous.comp h.continuous)⟩ : C(X, X × X))
      (⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩ : C(X, X × X)) := by
  obtain ⟨H⟩ := hh.trans hk.symm
  refine ⟨{
    toFun := fun p => (p.2, k.symm (H (p.1, m.symm p.2)))
    continuous_toFun := continuous_snd.prodMk
      (k.symm.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk (m.symm.continuous.comp continuous_snd))))
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    change (x, k.symm (H (0, m.symm x))) = (x, k.symm (h x))
    have h0 : H (0, m.symm x) = h (m (m.symm x)) := H.map_zero_left _
    rw [h0, m.apply_symm_apply]
  · intro x
    change (x, k.symm (H (1, m.symm x))) = (x, x)
    have h1 : H (1, m.symm x) = k (m (m.symm x)) := H.map_one_left _
    rw [h1, m.apply_symm_apply, k.symm_apply_apply]

open Filter
open scoped Topology

/-- Li–Sheng, proof of Theorem 6.32, line 2851, marking uniqueness.
In a common complex coordinate, two holomorphic maps agreeing at z
have equal germs or their difference has strictly positive finite
vanishing order and the coincidence is isolated. Taking g to be the
identity gives the local graph–diagonal calculation. -/
theorem coincidenceGerm {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (he : f z = g z) :
    (∀ᶠ w in 𝓝 z, f w = g w) ∨
      ∃ (d : ℕ) (u : ℂ → ℂ), 0 < d ∧ AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
        ∀ᶠ w in 𝓝 z, f w - g w = (w - z) ^ d * u w ∧
          (f w = g w ↔ w = z) := by
  by_cases h : ∀ᶠ w in 𝓝 z, f w = g w
  · exact Or.inl h
  right
  have hn : ¬ ∀ᶠ w in 𝓝 z, (f - g) w = 0 := by
    intro hz
    apply h
    filter_upwards [hz] with w hw
    exact sub_eq_zero.mp hw
  obtain ⟨d, u, hu, hu0, hdu⟩ :=
    (hf.sub hg).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have fac : ∀ᶠ w in 𝓝 z, f w - g w = (w - z) ^ d * u w := by
    filter_upwards [hdu] with w hw
    simpa only [Pi.sub_apply, smul_eq_mul] using hw
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hd0
    have hz := fac.self_of_nhds
    rw [he, sub_self, hd0, pow_zero, one_mul] at hz
    exact hu0 hz.symm
  refine ⟨d, u, hd, hu, hu0, ?_⟩
  filter_upwards [fac, hu.continuousAt.eventually_ne hu0] with w hw hwu
  refine ⟨hw, ?_, ?_⟩
  · intro hwfg
    by_contra hwz
    exact mul_ne_zero (pow_ne_zero d (sub_ne_zero.mpr hwz)) hwu
      (hw.symm.trans (sub_eq_zero.mpr hwfg))
  · rintro rfl
    exact he

/-- Positive finite vanishing order of the graph difference in the
complex chart centred at a fixed point. -/
def HasPositiveFixedOrder {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (a : X → X) (x : X) : Prop :=
  let e := chartAt ℂ x
  ∃ (d : ℕ) (u : ℂ → ℂ), 0 < d ∧ AnalyticAt ℂ u (e x) ∧ u (e x) ≠ 0 ∧
    ∀ᶠ w in 𝓝 (e x), e (a (e.symm w)) - w = (w - e x) ^ d * u w

/-- Li–Sheng, proof of Theorem 6.32, line 2851, marking uniqueness.
For a nonidentity holomorphic self-map the fixed points are finite and
all local graph differences have positive finite order. Analyticity is
needed only in a common chart at each fixed point. -/
theorem finiteFixedPointsWithPositiveOrders
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    (a : X → X) (ha : Continuous a)
    (hol : ∀ x, a x = x → AnalyticAt ℂ
      ((chartAt ℂ x) ∘ a ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    (hne : a ≠ id) :
    {x | a x = x}.Finite ∧ ∀ x, a x = x → HasPositiveFixedOrder a x := by
  let F : Set X := {x | a x = x}
  have hF : IsClosed F := isClosed_eq ha continuous_id
  have localAlt (x : X) : x ∈ interior F ∨
      (∀ᶠ y in 𝓝 x, y ∈ F → y = x) ∧ (a x = x → HasPositiveFixedOrder a x) := by
    by_cases hx : a x = x
    · let e := chartAt ℂ x
      have hs : x ∈ e.source := mem_chart_source ℂ x
      have has : a x ∈ e.source := hx.symm ▸ hs
      have hnear : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hs
      have hanear : ∀ᶠ y in 𝓝 x, a y ∈ e.source :=
        ha.continuousAt.eventually
          (show ∀ᶠ z in 𝓝 (a x), z ∈ e.source from e.open_source.mem_nhds has)
      have heq : (e ∘ a ∘ e.symm) (e x) = id (e x) := by
        change e (a (e.symm (e x))) = e x
        rw [e.left_inv hs, hx]
      rcases coincidenceGerm (hol x hx) analyticAt_id heq with he | ho
      · left
        apply mem_interior_iff_mem_nhds.mpr
        change ∀ᶠ y in 𝓝 x, a y = y
        filter_upwards [hnear, hanear, (e.continuousAt hs).eventually he] with y hy hay hyc
        change e (a (e.symm (e y))) = e y at hyc
        rw [e.left_inv hy] at hyc
        exact e.injOn hay hy hyc
      · obtain ⟨d, u, hd, hu, hu0, hfac⟩ := ho
        right
        refine ⟨?_, fun _ => ⟨d, u, hd, hu, hu0, ?_⟩⟩
        · filter_upwards [hnear, (e.continuousAt hs).eventually hfac] with y hy hyc
          intro hyf
          change a y = y at hyf
          apply e.injOn hy hs
          apply hyc.2.mp
          change e (a (e.symm (e y))) = e y
          rw [e.left_inv hy, hyf]
        · filter_upwards [hfac] with w hw
          exact hw.1
    · right
      refine ⟨?_, fun he => (hx he).elim⟩
      have hout : ∀ᶠ y in 𝓝 x, y ∉ F := hF.isOpen_compl.mem_nhds hx
      filter_upwards [hout] with y hy
      exact fun hyf => (hy hyf).elim
  have hclosed : IsClosed (interior F) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hiso := ((localAlt x).resolve_left hx).1
    change ∀ᶠ y in 𝓝 x, y ∉ interior F
    filter_upwards [hiso] with y hy
    intro hyi
    have hyx : y = x := hy (interior_subset hyi)
    exact hx (hyx ▸ hyi)
  have hcl : IsClopen (interior F) := by
    constructor <;> first | exact hclosed | exact isOpen_interior
  have hno (x : X) : x ∉ interior F := by
    intro hx
    have hu : interior F = Set.univ := hcl.eq_univ ⟨x, hx⟩
    apply hne
    funext y
    have hy : y ∈ interior F := by rw [hu]; exact Set.mem_univ y
    exact interior_subset hy
  have hall (x : X) := (localAlt x).resolve_left (hno x)
  refine ⟨?_, fun x => (hall x).2⟩
  let U : X → Set X := fun x => interior {y | y ∈ F → y = x}
  have cover : Set.univ ⊆ ⋃ x, U x := by
    intro x _
    apply Set.mem_iUnion.mpr
    exact ⟨x, mem_interior_iff_mem_nhds.mpr (hall x).1⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => isOpen_interior) cover
  apply t.finite_toSet.subset
  intro y hy
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ y))
  obtain ⟨hxt, hyU⟩ := Set.mem_iUnion.mp hx
  have hxy : y ∈ F → y = x := interior_subset hyU
  exact (hxy hy).symm ▸ hxt

noncomputable section

/-- Winding measured by the increment of a continuous logarithm along
one positively oriented turn, parametrized from zero to 2π. -/
def HasLoopWinding (f : ℝ → ℂ) (d : ℤ) : Prop :=
  ∃ L : ℝ → ℂ, Continuous L ∧ (∀ t, Complex.exp (L t) = f t) ∧
    L (2 * Real.pi) - L 0 = (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)

private theorem constantOfExpOne (L : ℝ → ℂ) (hL : Continuous L)
    (he : ∀ t, Complex.exp (L t) = 1) (t : ℝ) : L t = L 0 := by
  let S := {s : ℝ | L s = L 0}
  have hc : IsClosed S := isClosed_eq hL continuous_const
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change L x = L 0 at hx
    have hi : Continuous (fun s => (L s - L 0).im) :=
      Complex.continuous_im.comp (hL.sub continuous_const)
    have hz : (L x - L 0).im = 0 := by rw [hx, sub_self, Complex.zero_im]
    have hlo : ∀ᶠ s in 𝓝 x, -Real.pi < (L s - L 0).im := by
      apply (isOpen_lt continuous_const hi).mem_nhds
      change -Real.pi < (L x - L 0).im
      rw [hz]
      exact neg_neg_of_pos Real.pi_pos
    have hhi : ∀ᶠ s in 𝓝 x, (L s - L 0).im < Real.pi := by
      apply (isOpen_lt hi continuous_const).mem_nhds
      change (L x - L 0).im < Real.pi
      rw [hz]
      exact Real.pi_pos
    change ∀ᶠ s in 𝓝 x, L s = L 0
    filter_upwards [hlo, hhi] with s hs₁ hs₂
    have hsub : Complex.exp (L s - L 0) = 1 := by
      rw [Complex.exp_sub, he, he, div_one]
    apply sub_eq_zero.mp
    rw [← Complex.log_exp hs₁ hs₂.le, hsub, Complex.log_one]
  have hcl : IsClopen S := by
    constructor <;> first | exact hc | exact ho
  have hall : S = Set.univ := hcl.eq_univ ⟨0, rfl⟩
  have ht : t ∈ S := by rw [hall]; exact Set.mem_univ t
  exact ht

/-- The winding does not depend on the choice of logarithm. -/
theorem HasLoopWinding.unique {f : ℝ → ℂ} {d j : ℤ}
    (hd : HasLoopWinding f d) (hj : HasLoopWinding f j) : d = j := by
  obtain ⟨L, hL, eL, incL⟩ := hd
  obtain ⟨M, hM, eM, incM⟩ := hj
  have he (t : ℝ) : Complex.exp (L t - M t) = 1 := by
    rw [Complex.exp_sub, eL, eM]
    apply div_self
    rw [← eL t]
    exact Complex.exp_ne_zero _
  have hdif := constantOfExpOne (fun t => L t - M t) (hL.sub hM) he (2 * Real.pi)
  change L (2 * Real.pi) - M (2 * Real.pi) = L 0 - M 0 at hdif
  have hinc : L (2 * Real.pi) - L 0 = M (2 * Real.pi) - M 0 := by
    rw [sub_eq_iff_eq_add.mp hdif]
    ring
  have hτ : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hcast : (d : ℂ) = (j : ℂ) :=
    mul_right_cancel₀ hτ (incL.symm.trans (hinc.trans incM))
  exact_mod_cast hcast

/-- A positively oriented coordinate circle. -/
def coordinateCircle (z : ℂ) (r t : ℝ) : ℂ :=
  z + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

private theorem coordinateCircleDist (z : ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    dist (coordinateCircle z r t) z = r := by
  rw [dist_eq_norm, coordinateCircle, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero, mul_one]

/-- The local argument principle for a single factored zero. The unit
factor has a logarithm after division by its value at the centre, so its
logarithmic increment vanishes. -/
theorem windingOfFactoredZero {f u : ℂ → ℂ} {z : ℂ} {d : ℕ}
    (hu : AnalyticAt ℂ u z) (hu0 : u z ≠ 0)
    (hfac : ∀ᶠ w in 𝓝 z, f w = (w - z) ^ d * u w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      HasLoopWinding (fun t => f (coordinateCircle z r t)) (d : ℤ) := by
  have hratio : ContinuousAt (fun w => u w / u z) z :=
    hu.continuousAt.div continuousAt_const hu0
  have hsl0 : u z / u z ∈ Complex.slitPlane := by
    rw [div_self hu0]
    exact Complex.one_mem_slitPlane
  have hsl : ∀ᶠ w in 𝓝 z, u w / u z ∈ Complex.slitPlane :=
    hratio.eventually (show ∀ᶠ v in 𝓝 (u z / u z), v ∈ Complex.slitPlane from
      Complex.isOpen_slitPlane.mem_nhds hsl0)
  let U := {w : ℂ | f w = (w - z) ^ d * u w ∧ AnalyticAt ℂ u w ∧
    u w ≠ 0 ∧ u w / u z ∈ Complex.slitPlane}
  have hU : U ∈ 𝓝 z := by
    change ∀ᶠ w in 𝓝 z, w ∈ U
    filter_upwards [hfac, hu.eventually_analyticAt,
      hu.continuousAt.eventually_ne hu0, hsl] with w hw ha hn hs
    exact ⟨hw, ha, hn, hs⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε, hε, ?_⟩
  intro r hr hre
  let p := coordinateCircle z r
  have hp : Continuous p :=
    continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)))
  have hg (t : ℝ) : p t ∈ U := by
    apply hball
    rw [Metric.mem_ball, show dist (p t) z = r from coordinateCircleDist z hr t]
    exact hre
  have hpEnd : p (2 * Real.pi) = p 0 := by
    dsimp only [p, coordinateCircle]
    have hc : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [hc, Complex.exp_two_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hlog : Continuous (fun t => Complex.log (u (p t) / u z)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨_, ha, _, hs⟩ := hg t
    have hquot : ContinuousAt (fun s => u (p s) / u z) t :=
      (ha.continuousAt.comp hp.continuousAt).div continuousAt_const hu0
    exact hquot.clog hs
  let L : ℝ → ℂ := fun t =>
    (d : ℂ) * (Complex.log (r : ℂ) + (t : ℂ) * Complex.I) +
      (Complex.log (u z) + Complex.log (u (p t) / u z))
  refine ⟨L, ?_, ?_, ?_⟩
  · exact (continuous_const.mul (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const))).add (continuous_const.add hlog)
  · intro t
    obtain ⟨hf, _, hn, _⟩ := hg t
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    change Complex.exp (L t) = f (p t)
    dsimp only [L]
    rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_add, Complex.exp_log hrc,
      Complex.exp_add, Complex.exp_log hu0, Complex.exp_log (div_ne_zero hn hu0),
      mul_comm (u z), div_mul_cancel₀ _ hu0, hf]
    have hpSub : p t - z = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      dsimp only [p, coordinateCircle]
      rw [add_sub_cancel_left]
    rw [hpSub]
  · dsimp only [L]
    rw [hpEnd, Complex.ofReal_zero]
    push_cast
    ring

/-- Li–Sheng, proof of Theorem 6.32, line 2851, marking uniqueness.
The local graph–diagonal index at every isolated fixed point is the
positive winding of the graph difference on all small coordinate circles.
The circle and its image remain in the common chart. -/
theorem positiveFixedPointWinding
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (a : X → X) (ha : Continuous a) (x : X) (hx : a x = x)
    (hord : HasPositiveFixedOrder a x) :
    let e := chartAt ℂ x
    ∃ d : ℤ, 0 < d ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      (∀ t : ℝ, coordinateCircle (e x) r t ∈ e.target ∧
        a (e.symm (coordinateCircle (e x) r t)) ∈ e.source) ∧
      ∀ j : ℤ, HasLoopWinding (fun t =>
        e (a (e.symm (coordinateCircle (e x) r t))) - coordinateCircle (e x) r t) j ↔
        j = d := by
  let e := chartAt ℂ x
  let z := e x
  let f : ℂ → ℂ := fun w => e (a (e.symm w)) - w
  obtain ⟨d, u, hd, hu, hu0, hfac⟩ := hord
  obtain ⟨ε, hε, hw⟩ := windingOfFactoredZero (f := f) (z := z) hu hu0 hfac
  have hs : x ∈ e.source := mem_chart_source ℂ x
  have ht : z ∈ e.target := e.map_source hs
  have has : a (e.symm z) ∈ e.source := by
    dsimp only [z]
    rw [e.left_inv hs, hx]
    exact hs
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ e.target ∧ a (e.symm w) ∈ e.source := by
    have h₁ : ∀ᶠ w in 𝓝 z, w ∈ e.target := e.open_target.mem_nhds ht
    have h₂ : ∀ᶠ y in 𝓝 (e.symm z), a y ∈ e.source :=
      ha.continuousAt.eventually (show ∀ᶠ v in 𝓝 (a (e.symm z)), v ∈ e.source from
        e.open_source.mem_nhds has)
    exact h₁.and ((e.symm.continuousAt ht).eventually h₂)
  obtain ⟨δ, hδ, hdom⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨(d : ℤ), by exact_mod_cast hd, min ε δ, lt_min hε hδ, ?_⟩
  intro r hr hrm
  obtain ⟨hre, hrd⟩ := lt_min_iff.mp hrm
  have wind := hw r hr hre
  constructor
  · intro t
    apply hdom
    rw [Metric.mem_ball, coordinateCircleDist _ hr]
    exact hrd
  · intro j
    exact ⟨fun hj => hj.unique wind, fun hj => hj.symm ▸ wind⟩

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking


namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open Filter
open scoped Topology Asymptotics

noncomputable section

/-- The divided difference, extended to the diagonal by the derivative. -/
def extendedSecant (f : ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  if p.1 = p.2 then deriv f p.1 else (f p.1 - f p.2) / (p.1 - p.2)

/-- Strict differentiability controls the off-diagonal quotient jointly
in both variables. Continuity of the derivative controls diagonal pairs. -/
theorem extendedSecant_continuousAt_diagonal {f : ℂ → ℂ} {z : ℂ}
    (hs : HasStrictDerivAt f (deriv f z) z)
    (hc : ContinuousAt (deriv f) z) :
    ContinuousAt (extendedSecant f) (z, z) := by
  have hrem : (fun p : ℂ × ℂ => f p.1 - f p.2 - (p.1 - p.2) • deriv f z)
      =o[𝓝 (z, z)] (fun p : ℂ × ℂ => p.1 - p.2) :=
    by
      rw [HasStrictDerivAt, hasDerivAtFilter_iff_hasFDerivAtFilter] at hs
      exact hs.isLittleO
  change Tendsto (extendedSecant f) (𝓝 (z, z)) (𝓝 (extendedSecant f (z, z)))
  have hz : extendedSecant f (z, z) = deriv f z := by
    simp [extendedSecant]
  rw [hz, Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, z),
      ‖f p.1 - f p.2 - (p.1 - p.2) • deriv f z‖ ≤ ε / 2 * ‖p.1 - p.2‖ :=
    hrem.def (half_pos hε)
  have hd : ∀ᶠ w in 𝓝 z, dist (deriv f w) (deriv f z) < ε :=
    Metric.tendsto_nhds.mp hc ε hε
  have hfst : Tendsto (@Prod.fst ℂ ℂ) (𝓝 (z, z)) (𝓝 z) :=
    continuous_fst.continuousAt
  filter_upwards [hev, hfst.eventually hd] with p hp hdp
  by_cases he : p.1 = p.2
  · rw [extendedSecant, if_pos he]
    exact hdp
  · have hn : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr he
    have hq : (f p.1 - f p.2) / (p.1 - p.2) - deriv f z =
        (f p.1 - f p.2 - (p.1 - p.2) • deriv f z) / (p.1 - p.2) := by
      rw [smul_eq_mul, eq_div_iff hn, sub_mul, div_mul_cancel₀ _ hn,
        mul_comm (p.1 - p.2)]
    rw [extendedSecant, if_neg he, dist_eq_norm, hq, norm_div,
      div_lt_iff₀ (norm_pos_iff.mpr hn)]
    exact hp.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε)
      (norm_pos_iff.mpr hn))

variable {X : Type*} [TopologicalSpace X]

/-- Li–Sheng, proof of Theorem 6.32, line 2851, marking uniqueness.
The local defining function of the diagonal is the second coordinate
minus the first. Its transition quotient extends along the diagonal by
the derivative of the coordinate change, as for the complex tangent line. -/
def diagonalTransition (e f : OpenPartialHomeomorph X ℂ) (p : X × X) : ℂ :=
  extendedSecant (f ∘ e.symm) (e p.2, e p.1)

theorem diagonalTransition_on_diagonal (e f : OpenPartialHomeomorph X ℂ)
    (x : X) : diagonalTransition e f (x, x) = deriv (f ∘ e.symm) (e x) := by
  simp [diagonalTransition, extendedSecant]

theorem diagonalTransition_off_diagonal (e f : OpenPartialHomeomorph X ℂ)
    {x y : X} (hx : x ∈ e.source) (hy : y ∈ e.source) (hne : y ≠ x) :
    diagonalTransition e f (x, y) = (f y - f x) / (e y - e x) := by
  have hne' : e y ≠ e x := fun h => hne (e.injOn hy hx h)
  simp only [diagonalTransition, extendedSecant, if_neg hne', Function.comp_apply,
    e.left_inv hy, e.left_inv hx]

/-- The extended quotient is continuous at a diagonal point whenever the
coordinate change is strictly differentiable there with continuous derivative. -/
theorem diagonalTransition_continuousAt_diagonal
    (e f : OpenPartialHomeomorph X ℂ) {x : X} (hx : x ∈ e.source)
    (hs : HasStrictDerivAt (f ∘ e.symm) (deriv (f ∘ e.symm) (e x)) (e x))
    (hc : ContinuousAt (deriv (f ∘ e.symm)) (e x)) :
    ContinuousAt (diagonalTransition e f) (x, x) := by
  have hp : ContinuousAt (fun p : X × X => (e p.2, e p.1)) (x, x) :=
    ((e.continuousAt hx).comp continuous_snd.continuousAt).prodMk
      ((e.continuousAt hx).comp continuous_fst.continuousAt)
  exact Filter.Tendsto.comp
    (extendedSecant_continuousAt_diagonal hs hc) hp

/-- The transition functions carry the actual local defining equations
of the diagonal to one another, including at their common zeros. -/
theorem diagonalTransition_mul_difference (e f : OpenPartialHomeomorph X ℂ)
    {x y : X} (hx : x ∈ e.source) (hy : y ∈ e.source) :
    diagonalTransition e f (x, y) * (e y - e x) = f y - f x := by
  by_cases h : y = x
  · subst y
    rw [sub_self, mul_zero, sub_self]
  · have hn : e y - e x ≠ 0 := sub_ne_zero.mpr (fun he => h (e.injOn hy hx he))
    rw [diagonalTransition_off_diagonal e f hx hy h, div_mul_cancel₀ _ hn]

/-- The cocycle identity on a common chart domain. Away from the diagonal
it is cancellation of differences. On the diagonal it is the chain rule. -/
theorem diagonalTransition_cocycle (e f g : OpenPartialHomeomorph X ℂ)
    {x y : X} (hex : x ∈ e.source) (hey : y ∈ e.source)
    (hfx : x ∈ f.source) (hfy : y ∈ f.source)
    (hef : DifferentiableAt ℂ (f ∘ e.symm) (e x))
    (hfg : DifferentiableAt ℂ (g ∘ f.symm) (f x)) :
    diagonalTransition e g (x, y) =
      diagonalTransition f g (x, y) * diagonalTransition e f (x, y) := by
  by_cases h : y = x
  · subst y
    rw [diagonalTransition_on_diagonal, diagonalTransition_on_diagonal,
      diagonalTransition_on_diagonal]
    have hval : (f ∘ e.symm) (e x) = f x := by
      rw [Function.comp_apply, e.left_inv hex]
    have houter : HasDerivAt (g ∘ f.symm) (deriv (g ∘ f.symm) (f x))
        ((f ∘ e.symm) (e x)) := by
      rw [hval]
      exact hfg.hasDerivAt
    have hcomp := houter.comp (e x) hef.hasDerivAt
    have hnear : ∀ᶠ w in 𝓝 (e x), e.symm w ∈ f.source := by
      have hmem : e.symm (e x) ∈ f.source := by
        rw [e.left_inv hex]
        exact hfx
      exact (e.symm.continuousAt (e.map_source hex)).eventually
        (show ∀ᶠ v in 𝓝 (e.symm (e x)), v ∈ f.source from
          f.open_source.mem_nhds hmem)
    have hEq : (g ∘ e.symm) =ᶠ[𝓝 (e x)] ((g ∘ f.symm) ∘ (f ∘ e.symm)) := by
      filter_upwards [hnear] with w hw
      simp only [Function.comp_apply, f.left_inv hw]
    exact (hcomp.congr_of_eventuallyEq hEq).deriv
  · have hn : e y - e x ≠ 0 := sub_ne_zero.mpr (fun he => h (e.injOn hey hex he))
    apply mul_right_cancel₀ hn
    rw [diagonalTransition_mul_difference e g hex hey, mul_assoc,
      diagonalTransition_mul_difference e f hex hey,
      diagonalTransition_mul_difference f g hfx hfy]

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking


namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open Filter
open scoped Topology

noncomputable section

/-- Continuous complex line bundle data in local scalar coordinates.
The transition from chart i to chart j acts by multiplication. -/
structure ComplexLineAtlas (B ι : Type*) [TopologicalSpace B] where
  domain : ι → Set B
  open_domain : ∀ i, IsOpen (domain i)
  cover : ∀ b, ∃ i, b ∈ domain i
  transition : ι → ι → B → ℂ
  continuous_transition : ∀ i j b, b ∈ domain i → b ∈ domain j →
    ContinuousAt (transition i j) b
  self_transition : ∀ i b, b ∈ domain i → transition i i b = 1
  cocycle : ∀ i j k b, b ∈ domain i → b ∈ domain j → b ∈ domain k →
    transition i k b = transition j k b * transition i j b

namespace ComplexLineAtlas

variable {B ι : Type*} [TopologicalSpace B]

theorem transition_ne_zero (L : ComplexLineAtlas B ι) (i j : ι) {b : B}
    (hi : b ∈ L.domain i) (hj : b ∈ L.domain j) : L.transition i j b ≠ 0 := by
  intro hz
  have h := L.cocycle i j i b hi hj hi
  rw [L.self_transition i b hi, hz, mul_zero] at h
  exact one_ne_zero h

/-- Local scalar representatives of a continuous section. -/
def IsSection (L : ComplexLineAtlas B ι) (s : ι → B → ℂ) : Prop :=
  (∀ i b, b ∈ L.domain i → ContinuousAt (s i) b) ∧
  ∀ i j b, b ∈ L.domain i → b ∈ L.domain j →
    L.transition i j b * s i b = s j b

end ComplexLineAtlas

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The extra patch is the complement of the diagonal. The other
patches are products of a complex coordinate domain with itself. -/
def diagonalPatch : Option X → Set (X × X)
  | none => {p | p.2 ≠ p.1}
  | some i => {p | p.1 ∈ (chartAt ℂ i).source ∧ p.2 ∈ (chartAt ℂ i).source}

def diagonalEquation : Option X → X × X → ℂ
  | none => fun _ => 1
  | some i => fun p => chartAt ℂ i p.2 - chartAt ℂ i p.1

def diagonalChange (i j : Option X) (p : X × X) : ℂ :=
  match i, j with
  | some a, some b => diagonalTransition (chartAt ℂ a) (chartAt ℂ b) p
  | _, _ => diagonalEquation j p / diagonalEquation i p

theorem diagonalPatch_open [T2Space X] (i : Option X) :
    IsOpen (diagonalPatch i) := by
  cases i with
  | none =>
    exact (isClosed_eq (continuous_snd : Continuous (@Prod.snd X X))
      continuous_fst).isOpen_compl
  | some i =>
    exact ((chartAt ℂ i).open_source.preimage continuous_fst).inter
      ((chartAt ℂ i).open_source.preimage continuous_snd)

theorem diagonalEquation_continuousAt (i : Option X) {p : X × X}
    (hi : p ∈ diagonalPatch i) : ContinuousAt (diagonalEquation i) p := by
  cases i with
  | none => exact continuousAt_const
  | some i =>
    change p.1 ∈ (chartAt ℂ i).source ∧ p.2 ∈ (chartAt ℂ i).source at hi
    exact (((chartAt ℂ i).continuousAt hi.2).comp continuous_snd.continuousAt).sub
      (((chartAt ℂ i).continuousAt hi.1).comp continuous_fst.continuousAt)

theorem diagonalEquation_zero_iff (i : Option X) {p : X × X}
    (hi : p ∈ diagonalPatch i) : diagonalEquation i p = 0 ↔ p.2 = p.1 := by
  cases i with
  | none =>
    change p.2 ≠ p.1 at hi
    change (1 : ℂ) = 0 ↔ p.2 = p.1
    exact ⟨fun h => (one_ne_zero h).elim, fun h => (hi h).elim⟩
  | some i =>
    change p.1 ∈ (chartAt ℂ i).source ∧ p.2 ∈ (chartAt ℂ i).source at hi
    change chartAt ℂ i p.2 - chartAt ℂ i p.1 = 0 ↔ p.2 = p.1
    rw [sub_eq_zero]
    exact ⟨fun h => (chartAt ℂ i).injOn hi.2 hi.1 h,
      fun h => congrArg (chartAt ℂ i) h⟩

private theorem diagonalChange_off (i j : Option X) {p : X × X}
    (hi : p ∈ diagonalPatch i) (hne : p.2 ≠ p.1) :
    diagonalChange i j p = diagonalEquation j p / diagonalEquation i p := by
  cases i with
  | none => rfl
  | some i =>
    cases j with
    | none => rfl
    | some j =>
      change p.1 ∈ (chartAt ℂ i).source ∧ p.2 ∈ (chartAt ℂ i).source at hi
      exact diagonalTransition_off_diagonal (chartAt ℂ i) (chartAt ℂ j)
        hi.1 hi.2 hne

theorem diagonalChange_mul (i j : Option X) {p : X × X}
    (hi : p ∈ diagonalPatch i) (hj : p ∈ diagonalPatch j) :
    diagonalChange i j p * diagonalEquation i p = diagonalEquation j p := by
  by_cases he : p.2 = p.1
  · rw [(diagonalEquation_zero_iff i hi).mpr he,
      (diagonalEquation_zero_iff j hj).mpr he, mul_zero]
  · have hn : diagonalEquation i p ≠ 0 :=
      fun h => he ((diagonalEquation_zero_iff i hi).mp h)
    rw [diagonalChange_off i j hi he, div_mul_cancel₀ _ hn]

private theorem diagonalChange_self (i : Option X) {p : X × X}
    (hi : p ∈ diagonalPatch i) : diagonalChange i i p = 1 := by
  by_cases he : p.2 = p.1
  · rcases p with ⟨x, y⟩
    change y = x at he
    subst y
    cases i with
    | none =>
      change x ≠ x at hi
      exact (hi rfl).elim
    | some i =>
      let e := chartAt ℂ i
      change x ∈ e.source ∧ x ∈ e.source at hi
      change diagonalTransition e e (x, x) = 1
      rw [diagonalTransition_on_diagonal]
      have ht : ∀ᶠ w in 𝓝 (e x), w ∈ e.target :=
        e.open_target.mem_nhds (e.map_source hi.1)
      have heq : (e ∘ e.symm) =ᶠ[𝓝 (e x)] (id : ℂ → ℂ) := by
        filter_upwards [ht] with w hw
        exact e.right_inv hw
      exact ((hasDerivAt_id (e x)).congr_of_eventuallyEq heq).deriv
  · have hn : diagonalEquation i p ≠ 0 :=
      fun h => he ((diagonalEquation_zero_iff i hi).mp h)
    rw [diagonalChange_off i i hi he, div_self hn]

/-- The regularity of the coordinate changes used in the divided
quotient construction. Both derivatives are taken in complex coordinates. -/
def RegularDiagonalCharts (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : Prop :=
  ∀ i j x : X, x ∈ (chartAt ℂ i).source → x ∈ (chartAt ℂ j).source →
    let e := chartAt ℂ i
    let f := chartAt ℂ j
    HasStrictDerivAt (f ∘ e.symm) (deriv (f ∘ e.symm) (e x)) (e x) ∧
      ContinuousAt (deriv (f ∘ e.symm)) (e x)

private theorem diagonalChange_continuousAt [T2Space X]
    (hreg : RegularDiagonalCharts X) (i j : Option X) {p : X × X}
    (hi : p ∈ diagonalPatch i) (hj : p ∈ diagonalPatch j) :
    ContinuousAt (diagonalChange i j) p := by
  by_cases he : p.2 = p.1
  · rcases p with ⟨x, y⟩
    change y = x at he
    subst y
    cases i with
    | none =>
      change x ≠ x at hi
      exact (hi rfl).elim
    | some i =>
      cases j with
      | none =>
        change x ≠ x at hj
        exact (hj rfl).elim
      | some j =>
        change x ∈ (chartAt ℂ i).source ∧ x ∈ (chartAt ℂ i).source at hi
        change x ∈ (chartAt ℂ j).source ∧ x ∈ (chartAt ℂ j).source at hj
        obtain ⟨hs, hc⟩ := hreg i j x hi.1 hj.1
        exact diagonalTransition_continuousAt_diagonal (chartAt ℂ i)
          (chartAt ℂ j) hi.1 hs hc
  · have hn : diagonalEquation i p ≠ 0 :=
      fun h => he ((diagonalEquation_zero_iff i hi).mp h)
    have hc : ContinuousAt (fun q => diagonalEquation j q / diagonalEquation i q) p :=
      (diagonalEquation_continuousAt j hj).div
        (diagonalEquation_continuousAt i hi) hn
    have hnear : ∀ᶠ q in 𝓝 p, q.2 ≠ q.1 :=
      (diagonalPatch_open (X := X) none).mem_nhds he
    have hdom : ∀ᶠ q in 𝓝 p, q ∈ diagonalPatch i :=
      (diagonalPatch_open i).mem_nhds hi
    have heq : (fun q => diagonalEquation j q / diagonalEquation i q) =ᶠ[𝓝 p]
        diagonalChange i j := by
      filter_upwards [hnear, hdom] with q hq hqi
      exact (diagonalChange_off i j hqi hq).symm
    change Tendsto (diagonalChange i j) (𝓝 p) (𝓝 (diagonalChange i j p))
    rw [diagonalChange_off i j hi he]
    exact hc.tendsto.congr' heq

private theorem diagonalChange_cocycle (hreg : RegularDiagonalCharts X)
    (i j k : Option X) {p : X × X} (hi : p ∈ diagonalPatch i)
    (hj : p ∈ diagonalPatch j) (hk : p ∈ diagonalPatch k) :
    diagonalChange i k p = diagonalChange j k p * diagonalChange i j p := by
  by_cases he : p.2 = p.1
  · rcases p with ⟨x, y⟩
    change y = x at he
    subst y
    cases i with
    | none =>
      change x ≠ x at hi
      exact (hi rfl).elim
    | some i =>
      cases j with
      | none =>
        change x ≠ x at hj
        exact (hj rfl).elim
      | some j =>
        cases k with
        | none =>
          change x ≠ x at hk
          exact (hk rfl).elim
        | some k =>
          change x ∈ (chartAt ℂ i).source ∧ x ∈ (chartAt ℂ i).source at hi
          change x ∈ (chartAt ℂ j).source ∧ x ∈ (chartAt ℂ j).source at hj
          change x ∈ (chartAt ℂ k).source ∧ x ∈ (chartAt ℂ k).source at hk
          exact diagonalTransition_cocycle (chartAt ℂ i) (chartAt ℂ j)
            (chartAt ℂ k) hi.1 hi.2 hj.1 hj.2
            (hreg i j x hi.1 hj.1).1.hasDerivAt.differentiableAt
            (hreg j k x hj.1 hk.1).1.hasDerivAt.differentiableAt
  · have hn : diagonalEquation i p ≠ 0 :=
      fun h => he ((diagonalEquation_zero_iff i hi).mp h)
    apply mul_right_cancel₀ hn
    rw [diagonalChange_mul i k hi hk, mul_assoc,
      diagonalChange_mul i j hi hj, diagonalChange_mul j k hj hk]

/-- The line of the diagonal on the whole product, including pairs
which do not belong to any common coordinate domain. -/
def diagonalLine [T2Space X] (hreg : RegularDiagonalCharts X) :
    ComplexLineAtlas (X × X) (Option X) where
  domain := diagonalPatch
  open_domain := diagonalPatch_open
  cover := by
    rintro ⟨x, y⟩
    by_cases he : y = x
    · subst y
      exact ⟨some x, mem_chart_source ℂ x, mem_chart_source ℂ x⟩
    · exact ⟨none, he⟩
  transition := diagonalChange
  continuous_transition := fun i j _ hi hj =>
    diagonalChange_continuousAt hreg i j hi hj
  self_transition := fun i _ hi => diagonalChange_self i hi
  cocycle := fun i j k _ hi hj hk => diagonalChange_cocycle hreg i j k hi hj hk

/-- Li–Sheng, proof of Theorem 6.32, line 2851, marking uniqueness.
The diagonal has a global defining section of its divisor line. Its
zero set is precisely the diagonal and the restriction of the line to
the diagonal has the tangent coordinate changes, with the convention
that the normal coordinate is the second coordinate minus the first. -/
theorem diagonalLine_section [T2Space X] (hreg : RegularDiagonalCharts X) :
    (diagonalLine hreg).IsSection diagonalEquation ∧
    (∀ (i : Option X) (p : X × X), p ∈ (diagonalLine hreg).domain i →
      (diagonalEquation i p = 0 ↔ p.2 = p.1)) ∧
    (∀ i j x : X, (diagonalLine hreg).transition (some i) (some j) (x, x) =
      deriv (chartAt ℂ j ∘ (chartAt ℂ i).symm) (chartAt ℂ i x)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun i _ hi => diagonalEquation_continuousAt i hi
  · exact fun i j _ hi hj => diagonalChange_mul i j hi hj
  · exact fun i _ hi => diagonalEquation_zero_iff i hi
  · exact fun i j x => diagonalTransition_on_diagonal (chartAt ℂ i) (chartAt ℂ j) x

end

namespace ComplexLineAtlas

noncomputable section

variable {B ι : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B]

/-- A finite family of continuous weights subordinate to the line charts.
Each weight vanishes on a neighborhood of every point outside its chart. -/
private theorem finiteWeights (L : ComplexLineAtlas B ι) :
    ∃ (a : B → ι) (w : B → B → ℝ) (s : Finset B),
      (∀ b, Continuous (w b)) ∧
      (∀ b x, x ∉ L.domain (a b) → ∀ᶠ y in 𝓝 x, w b y = 0) ∧
      ∀ x, ∃ b ∈ s, 0 < w b x := by
  classical
  choose a ha using L.cover
  have localWeight (b : B) : ∃ w : B → ℝ, Continuous w ∧ 0 < w b ∧
      ∀ x, x ∉ L.domain (a b) → ∀ᶠ y in 𝓝 x, w y = 0 := by
    have hd : Disjoint (L.domain (a b))ᶜ ({b} : Set B) := by
      apply Set.disjoint_left.mpr
      intro x hx hxb
      have he : x = b := Set.mem_singleton_iff.mp hxb
      subst x
      exact hx (ha b)
    obtain ⟨f, hf₀, hf₁, _⟩ := exists_continuous_zero_one_of_isClosed
      (L.open_domain (a b)).isClosed_compl isClosed_singleton hd
    refine ⟨fun y => max (f y - 1 / 2) 0,
      (f.continuous.sub continuous_const).max continuous_const, ?_, ?_⟩
    · have hb : f b = 1 := hf₁ (Set.mem_singleton b)
      change 0 < max (f b - 1 / 2) 0
      rw [hb]
      exact lt_of_lt_of_le (sub_pos.mpr (half_lt_self zero_lt_one)) (le_max_left _ _)
    · intro x hx
      have hz : f x = 0 := hf₀ hx
      have hnear : ∀ᶠ y in 𝓝 x, f y < 1 / 2 := by
        apply (isOpen_lt f.continuous continuous_const).mem_nhds
        change f x < 1 / 2
        rw [hz]
        exact half_pos zero_lt_one
      filter_upwards [hnear] with y hy
      exact max_eq_right (sub_nonpos.mpr hy.le)
  choose w hw hpos hoff using localWeight
  let U : B → Set B := fun b => {x | 0 < w b x}
  have ho (b : B) : IsOpen (U b) := isOpen_lt continuous_const (hw b)
  have hc : Set.univ ⊆ ⋃ b, U b := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hpos x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨a, w, s, hw, hoff, ?_⟩
  intro x
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hbs, hbx⟩ := Set.mem_iUnion.mp hb
  exact ⟨b, hbs, hbx⟩

/-- Li–Sheng, proof of Theorem 6.32, line 2851, marking uniqueness.
For the homotopy comparison of the graph and diagonal pullbacks, construct
continuous fiber maps between nearby points of a compact base. The sum of
weighted chart identifications is a positive scalar on the diagonal.
The change-of-coordinate identity makes nonvanishing independent of the
two charts used to express the map. -/
theorem exists_nearDiagonalTransport (L : ComplexLineAtlas B ι) :
    ∃ K : ι → ι → B × B → ℂ,
      (∀ i j p, p.1 ∈ L.domain i → p.2 ∈ L.domain j →
        ContinuousAt (K i j) p) ∧
      (∀ i j k l p, p.1 ∈ L.domain i → p.2 ∈ L.domain j →
        p.1 ∈ L.domain k → p.2 ∈ L.domain l →
        L.transition j l p.2 * K i j p = K k l p * L.transition i k p.1) ∧
      ∀ x : B, ∀ᶠ p in 𝓝 (x, x), ∀ i j,
        p.1 ∈ L.domain i → p.2 ∈ L.domain j → K i j p ≠ 0 := by
  classical
  obtain ⟨a, w, s, hw, hoff, hcover⟩ := L.finiteWeights
  let part : ι → ι → B → B × B → ℂ := fun i j b p =>
    ((w b p.1 : ℂ) * (w b p.2 : ℂ)) *
      (L.transition (a b) j p.2 * L.transition i (a b) p.1)
  let K : ι → ι → B × B → ℂ := fun i j p => ∑ b ∈ s, part i j b p
  have hzero (b x : B) (hx : x ∉ L.domain (a b)) : w b x = 0 :=
    (hoff b x hx).self_of_nhds
  have hpart (i j : ι) (p : B × B) (hi : p.1 ∈ L.domain i)
      (hj : p.2 ∈ L.domain j) (b : B) : ContinuousAt (part i j b) p := by
    have cf : ContinuousAt (@Prod.fst B B) p := continuous_fst.continuousAt
    have cs : ContinuousAt (@Prod.snd B B) p := continuous_snd.continuousAt
    by_cases h : p.1 ∈ L.domain (a b) ∧ p.2 ∈ L.domain (a b)
    · have cw : Continuous (fun x => (w b x : ℂ)) :=
        Complex.continuous_ofReal.comp (hw b)
      exact ((cw.continuousAt.comp cf).mul (cw.continuousAt.comp cs)).mul
        (((L.continuous_transition (a b) j p.2 h.2 hj).comp cs).mul
          ((L.continuous_transition i (a b) p.1 hi h.1).comp cf))
    · have hz : ∀ᶠ q in 𝓝 p, part i j b q = 0 := by
        by_cases hx : p.1 ∈ L.domain (a b)
        · have hy : p.2 ∉ L.domain (a b) := fun hy => h ⟨hx, hy⟩
          filter_upwards [cs.eventually (hoff b p.2 hy)] with q hq
          simp only [part, hq, Complex.ofReal_zero, mul_zero, zero_mul]
        · filter_upwards [cf.eventually (hoff b p.1 hx)] with q hq
          simp only [part, hq, Complex.ofReal_zero, zero_mul]
      change Tendsto (part i j b) (𝓝 p) (𝓝 (part i j b p))
      rw [hz.self_of_nhds]
      have he : (fun _ : B × B => (0 : ℂ)) =ᶠ[𝓝 p] part i j b := by
        filter_upwards [hz] with q hq
        exact hq.symm
      exact tendsto_const_nhds.congr' he
  have hcont (i j : ι) (p : B × B) (hi : p.1 ∈ L.domain i)
      (hj : p.2 ∈ L.domain j) : ContinuousAt (K i j) p := by
    have aux (t : Finset B) :
        ContinuousAt (fun q => ∑ b ∈ t, part i j b q) p := by
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuousAt_const
      | insert b t hb ih =>
        simp only [Finset.sum_insert hb]
        exact (hpart i j p hi hj b).add ih
    exact aux s
  have hchange (i j k l : ι) (p : B × B) (hi : p.1 ∈ L.domain i)
      (hj : p.2 ∈ L.domain j) (hk : p.1 ∈ L.domain k) (hl : p.2 ∈ L.domain l) :
      L.transition j l p.2 * K i j p = K k l p * L.transition i k p.1 := by
    dsimp only [K]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hx : p.1 ∈ L.domain (a b)
    · by_cases hy : p.2 ∈ L.domain (a b)
      · dsimp only [part]
        rw [L.cocycle (a b) j l p.2 hy hj hl,
          L.cocycle i k (a b) p.1 hi hk hx]
        ring
      · simp only [part, hzero b p.2 hy, Complex.ofReal_zero, mul_zero, zero_mul]
    · simp only [part, hzero b p.1 hx, Complex.ofReal_zero, zero_mul, mul_zero]
  have hdiag (i : ι) (x : B) (hi : x ∈ L.domain i) : K i i (x, x) ≠ 0 := by
    obtain ⟨b, hb, hbx⟩ := hcover x
    have hpos : 0 < ∑ c ∈ s, (w c x) ^ 2 :=
      Finset.sum_pos' (fun c _ => sq_nonneg (w c x)) ⟨b, hb, pow_pos hbx 2⟩
    have he : K i i (x, x) = ((∑ c ∈ s, (w c x) ^ 2 : ℝ) : ℂ) := by
      dsimp only [K]
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : x ∈ L.domain (a c)
      · have hloop : L.transition (a c) i x * L.transition i (a c) x = 1 :=
          (L.cocycle i (a c) i x hi hc hi).symm.trans (L.self_transition i x hi)
        simp only [part, hloop, mul_one, pow_two, Complex.ofReal_mul]
      · simp [part, hzero c x hc]
    rw [he]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨K, hcont, hchange, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := L.cover x
  have cf : ContinuousAt (@Prod.fst B B) (x, x) := continuous_fst.continuousAt
  have cs : ContinuousAt (@Prod.snd B B) (x, x) := continuous_snd.continuousAt
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ L.domain i := (L.open_domain i).mem_nhds hi
  have hn : ∀ᶠ p in 𝓝 (x, x), K i i p ≠ 0 :=
    (hcont i i (x, x) hi hi).eventually_ne (hdiag i x hi)
  filter_upwards [cf.eventually hnear, cs.eventually hnear, hn] with p hp₁ hp₂ hp
  intro k l hk hl hz
  have he := hchange i i k l p hp₁ hp₂ hk hl
  rw [hz, zero_mul] at he
  exact mul_ne_zero (L.transition_ne_zero i l hp₂ hl) hp he

end

end ComplexLineAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking


namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.ComplexLineAtlas

open Filter
open scoped Topology ContinuousMap unitInterval

noncomputable section

variable {B ι X : Type*} [TopologicalSpace B] [TopologicalSpace X]

/-- An isomorphism of two pullbacks, given by its nonzero scalar in
any pair of local frames. The first chart is the source frame. -/
def HasPullbackIso (L : ComplexLineAtlas B ι) (f g : X → B) : Prop :=
  ∃ A : ι → ι → X → ℂ,
    (∀ i j x, f x ∈ L.domain i → g x ∈ L.domain j →
      ContinuousAt (A i j) x ∧ A i j x ≠ 0) ∧
    ∀ i j k l x, f x ∈ L.domain i → g x ∈ L.domain j →
      f x ∈ L.domain k → g x ∈ L.domain l →
      L.transition j l (g x) * A i j x = A k l x * L.transition i k (f x)

theorem reflPullbackIso (L : ComplexLineAtlas B ι) {f : X → B}
    (hf : Continuous f) : L.HasPullbackIso f f := by
  refine ⟨fun i j x => L.transition i j (f x), ?_, ?_⟩
  · intro i j x hi hj
    exact ⟨(L.continuous_transition i j (f x) hi hj).comp hf.continuousAt,
      L.transition_ne_zero i j hi hj⟩
  · intro i j k l x hi hj hk hl
    exact (L.cocycle i j l (f x) hi hj hl).symm.trans
      (L.cocycle i k l (f x) hi hk hl)

/-- Composition is independent of the chosen intermediate frame.
Locally a fixed intermediate frame therefore witnesses continuity. -/
theorem composePullbackIso (L : ComplexLineAtlas B ι) {f g h : X → B}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfg : L.HasPullbackIso f g) (hgh : L.HasPullbackIso g h) :
    L.HasPullbackIso f h := by
  classical
  obtain ⟨A, hA, eA⟩ := hfg
  obtain ⟨D, hD, eD⟩ := hgh
  choose a ha using fun x : X => L.cover (g x)
  let C : ι → ι → X → ℂ := fun i k x => D (a x) k x * A i (a x) x
  have localFormula (i j k : ι) (x : X) (hi : f x ∈ L.domain i)
      (hj : g x ∈ L.domain j) (hk : h x ∈ L.domain k) :
      C i k x = D j k x * A i j x := by
    have ea := eA i (a x) i j x hi (ha x) hi hj
    have ed := eD (a x) k j k x (ha x) hk hj hk
    rw [L.self_transition i (f x) hi, mul_one] at ea
    rw [L.self_transition k (h x) hk, one_mul] at ed
    change D (a x) k x * A i (a x) x = D j k x * A i j x
    rw [ed, mul_assoc, ea]
  refine ⟨C, ?_, ?_⟩
  · intro i k x hi hk
    obtain ⟨j, hj⟩ := L.cover (g x)
    obtain ⟨ca, na⟩ := hA i j x hi hj
    obtain ⟨cd, nd⟩ := hD j k x hj hk
    refine ⟨?_, ?_⟩
    · have hfi : ∀ᶠ y in 𝓝 x, f y ∈ L.domain i :=
        (L.open_domain i).preimage hf |>.mem_nhds hi
      have hgj : ∀ᶠ y in 𝓝 x, g y ∈ L.domain j :=
        (L.open_domain j).preimage hg |>.mem_nhds hj
      have hhk : ∀ᶠ y in 𝓝 x, h y ∈ L.domain k :=
        (L.open_domain k).preimage hh |>.mem_nhds hk
      have he : (fun y => D j k y * A i j y) =ᶠ[𝓝 x] C i k := by
        filter_upwards [hfi, hgj, hhk] with y hyi hyj hyk
        exact (localFormula i j k y hyi hyj hyk).symm
      change Tendsto (C i k) (𝓝 x) (𝓝 (C i k x))
      rw [localFormula i j k x hi hj hk]
      exact (cd.mul ca).tendsto.congr' he
    · rw [localFormula i j k x hi hj hk]
      exact mul_ne_zero nd na
  · intro i k l m x hi hk hl hm
    obtain ⟨j, hj⟩ := L.cover (g x)
    have ea := eA i j l j x hi hj hl hj
    have ed := eD j k j m x hj hk hj hm
    rw [L.self_transition j (g x) hj, one_mul] at ea
    rw [L.self_transition j (g x) hj, mul_one] at ed
    rw [localFormula i j k x hi hj hk, localFormula l j m x hl hj hm,
      ← mul_assoc, ed, mul_assoc, ea]

/-- Compactness of the parameter space X makes a neighborhood condition
along a whole time slice uniform in x. -/
private theorem uniformSlice [CompactSpace X]
    (t : I) (P : I → X → Prop)
    (hP : ∀ x : X, ∀ᶠ p in 𝓝 (t, x), P p.1 p.2) :
    ∀ᶠ u in 𝓝 t, ∀ x, P u x := by
  let U : Set (I × X) := interior {p | P p.1 p.2}
  have ho : IsOpen U := isOpen_interior
  have hc : IsClosed (Prod.fst '' Uᶜ) :=
    (ho.isClosed_compl.isCompact.image continuous_fst).isClosed
  have ht : t ∉ Prod.fst '' Uᶜ := by
    rintro ⟨⟨u, x⟩, hu, he⟩
    change u = t at he
    subst u
    exact hu (mem_interior_iff_mem_nhds.mpr (hP x))
  have hn : ∀ᶠ u in 𝓝 t, u ∉ Prod.fst '' Uᶜ := hc.isOpen_compl.mem_nhds ht
  filter_upwards [hn] with u hu
  intro x
  have hx : (u, x) ∈ U := by
    by_contra h
    exact hu ⟨(u, x), h, rfl⟩
  exact interior_subset hx

/-- Li–Sheng, proof of Theorem 6.32, line 2851, marking uniqueness.
The pullbacks of the diagonal line along homotopic maps are isomorphic.
Nearby time slices are compared uniformly by the weighted transport.
The times reachable from zero form a clopen subset of the unit interval. -/
theorem homotopic_pullbackIso [CompactSpace B] [T2Space B] [CompactSpace X]
    (L : ComplexLineAtlas B ι) {f g : C(X, B)}
    (hfg : ContinuousMap.Homotopic f g) : L.HasPullbackIso f g := by
  obtain ⟨H⟩ := hfg
  obtain ⟨K, hK, eK, nK⟩ := L.exists_nearDiagonalTransport
  let F : I → X → B := fun t x => H (t, x)
  have hF (t : I) : Continuous (F t) :=
    H.continuous.comp (continuous_const.prodMk continuous_id)
  let Good : B × B → Prop := fun p => ∀ i j,
    p.1 ∈ L.domain i → p.2 ∈ L.domain j → K i j p ≠ 0
  have compare (t u : I) (hn : ∀ x, Good (F t x, F u x)) :
      L.HasPullbackIso (F t) (F u) := by
    refine ⟨fun i j x => K i j (F t x, F u x), ?_, ?_⟩
    · intro i j x hi hj
      have hp : Continuous (fun y => (F t y, F u y)) := (hF t).prodMk (hF u)
      have hp' : ContinuousAt (fun y => (F t y, F u y)) x := hp.continuousAt
      exact ⟨Filter.Tendsto.comp (hK i j (F t x, F u x) hi hj) hp',
        hn x i j hi hj⟩
    · intro i j k l x hi hj hk hl
      exact eK i j k l (F t x, F u x) hi hj hk hl
  have near (t : I) : ∀ᶠ u in 𝓝 t,
      L.HasPullbackIso (F t) (F u) ∧ L.HasPullbackIso (F u) (F t) := by
    have hn : ∀ᶠ u in 𝓝 t, ∀ x : X,
        Good (F t x, F u x) ∧ Good (F u x, F t x) := by
      apply uniformSlice t (fun u x => Good (F t x, F u x) ∧ Good (F u x, F t x))
      intro x
      have h₁ : ContinuousAt (fun p : I × X => (F t p.2, H p)) (t, x) :=
        (((hF t).comp continuous_snd).prodMk H.continuous).continuousAt
      have h₂ : ContinuousAt (fun p : I × X => (H p, F t p.2)) (t, x) :=
        (H.continuous.prodMk ((hF t).comp continuous_snd)).continuousAt
      have hd : ∀ᶠ q in 𝓝 (F t x, F t x), Good q := nK (F t x)
      exact (h₁.eventually hd).and (h₂.eventually hd)
    filter_upwards [hn] with u hu
    exact ⟨compare t u (fun x => (hu x).1), compare u t (fun x => (hu x).2)⟩
  let R : Set I := {t | L.HasPullbackIso f (F t)}
  have hro : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change ∀ᶠ u in 𝓝 t, L.HasPullbackIso f (F u)
    filter_upwards [near t] with u hu
    exact L.composePullbackIso f.continuous (hF t) (hF u) ht hu.1
  have hrc : IsClosed R := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change ∀ᶠ u in 𝓝 t, ¬ L.HasPullbackIso f (F u)
    filter_upwards [near t] with u hu
    intro hr
    exact ht (L.composePullbackIso f.continuous (hF u) (hF t) hr hu.2)
  have hcl : IsClopen R := by
    constructor <;> first | exact hrc | exact hro
  have hzero : F 0 = ⇑f := funext fun x => H.map_zero_left x
  have hone : F 1 = ⇑g := funext fun x => H.map_one_left x
  have hr0 : (0 : I) ∈ R := by
    change L.HasPullbackIso f (F 0)
    rw [hzero]
    exact L.reflPullbackIso f.continuous
  have hall : R = Set.univ := hcl.eq_univ ⟨0, hr0⟩
  have hr1 : (1 : I) ∈ R := by
    rw [hall]
    exact Set.mem_univ _
  change L.HasPullbackIso f (F 1) at hr1
  rw [hone] at hr1
  exact hr1

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.ComplexLineAtlas

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open Filter
open scoped Topology ContinuousMap

noncomputable section

/-- Multiplying a local equation by a continuous nonvanishing factor
preserves its winding on sufficiently small coordinate circles. -/
private theorem windingMulLocalUnit {z : ℂ} {u f v : ℂ → ℂ}
    (hu : u z ≠ 0)
    (hnear : ∀ᶠ w in 𝓝 z, ContinuousAt u w ∧ v w = u w * f w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε → ∀ d : ℤ,
      HasLoopWinding (fun t => f (coordinateCircle z r t)) d →
      HasLoopWinding (fun t => v (coordinateCircle z r t)) d := by
  have hc : ContinuousAt u z := hnear.self_of_nhds.1
  have hratio : ContinuousAt (fun w => u w / u z) z :=
    hc.div continuousAt_const hu
  have hsl0 : u z / u z ∈ Complex.slitPlane := by
    rw [div_self hu]
    exact Complex.one_mem_slitPlane
  have hsl : ∀ᶠ w in 𝓝 z, u w / u z ∈ Complex.slitPlane :=
    hratio.eventually (show ∀ᶠ a in 𝓝 (u z / u z), a ∈ Complex.slitPlane from
      Complex.isOpen_slitPlane.mem_nhds hsl0)
  let U := {w : ℂ | ContinuousAt u w ∧ v w = u w * f w ∧
    u w ≠ 0 ∧ u w / u z ∈ Complex.slitPlane}
  have hU : U ∈ 𝓝 z := by
    change ∀ᶠ w in 𝓝 z, w ∈ U
    filter_upwards [hnear, hc.eventually_ne hu, hsl] with w hw hn hs
    exact ⟨hw.1, hw.2, hn, hs⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε, hε, ?_⟩
  intro r hr hre d hd
  obtain ⟨L, hL, eL, incL⟩ := hd
  let p := coordinateCircle z r
  have hp : Continuous p :=
    continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)))
  have hg (t : ℝ) : p t ∈ U := by
    apply hball
    rw [Metric.mem_ball, show dist (p t) z = r from coordinateCircleDist z hr t]
    exact hre
  have hpEnd : p (2 * Real.pi) = p 0 := by
    dsimp only [p, coordinateCircle]
    have he : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [he, Complex.exp_two_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hlog : Continuous (fun t => Complex.log (u (p t) / u z)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨ha, _, _, hs⟩ := hg t
    have hquot : ContinuousAt (fun s => u (p s) / u z) t :=
      (ha.comp hp.continuousAt).div continuousAt_const hu
    exact hquot.clog hs
  let A : ℝ → ℂ := fun t => Complex.log (u z) + Complex.log (u (p t) / u z)
  have cA : Continuous A := continuous_const.add hlog
  have eA (t : ℝ) : Complex.exp (A t) = u (p t) := by
    obtain ⟨_, _, hn, _⟩ := hg t
    dsimp only [A]
    rw [Complex.exp_add, Complex.exp_log hu, Complex.exp_log (div_ne_zero hn hu),
      mul_comm, div_mul_cancel₀ _ hu]
  have endA : A (2 * Real.pi) = A 0 := by
    dsimp only [A]
    rw [hpEnd]
  refine ⟨fun t => A t + L t, cA.add hL, ?_, ?_⟩
  · intro t
    have hv : v (p t) = u (p t) * f (p t) := (hg t).2.1
    have he : Complex.exp (L t) = f (p t) := eL t
    change Complex.exp (A t + L t) = v (p t)
    rw [Complex.exp_add, eA, he, hv]
  · change A (2 * Real.pi) + L (2 * Real.pi) - (A 0 + L 0) = _
    rw [endA]
    calc
      A 0 + L (2 * Real.pi) - (A 0 + L 0) = L (2 * Real.pi) - L 0 := by ring
      _ = _ := incL

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A continuous tangent field expressed in the complex coordinates of
all distinguished charts. The derivative of the coordinate change acts
on the tangent component. -/
def IsContinuousTangentField (V : X → X → ℂ) : Prop :=
  (∀ i x : X, x ∈ (chartAt ℂ i).source → ContinuousAt (V i) x) ∧
  ∀ i j x : X, x ∈ (chartAt ℂ i).source → x ∈ (chartAt ℂ j).source →
    deriv (chartAt ℂ j ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) * V i x = V j x

/-- The local index is measured in a positively oriented complex chart
on every sufficiently small circle around the point. -/
def HasTangentIndex (V : X → X → ℂ) (x : X) (d : ℤ) : Prop :=
  let e := chartAt ℂ x
  ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
    (∀ t : ℝ, coordinateCircle (e x) r t ∈ e.target) ∧
    HasLoopWinding (fun t => V x (e.symm (coordinateCircle (e x) r t))) d

/-- Transport the graph's defining section to the restriction of the
 diagonal line along the diagonal. In a chart containing a fixed point,
 the transported field is the graph difference times a continuous unit. -/
private theorem tangentFieldOfPullbackIso [T2Space X]
    (hreg : RegularDiagonalCharts X) (a : X → X) (ha : Continuous a)
    (hiso : (diagonalLine hreg).HasPullbackIso
      (fun x => (x, a x)) (fun x => (x, x))) :
    ∃ V : X → X → ℂ, IsContinuousTangentField V ∧
      (∀ i x : X, x ∈ (chartAt ℂ i).source → (V i x = 0 ↔ a x = x)) ∧
      ∀ x : X, a x = x → ∃ b : X → ℂ, b x ≠ 0 ∧
        ∀ᶠ y in 𝓝 x, ContinuousAt b y ∧
          V x y = b y * (chartAt ℂ x (a y) - chartAt ℂ x y) := by
  classical
  let M := diagonalLine hreg
  let F : X → X × X := fun x => (x, a x)
  let G : X → X × X := fun x => (x, x)
  have cF : Continuous F := continuous_id.prodMk ha
  change M.HasPullbackIso F G at hiso
  obtain ⟨A, hA, eA⟩ := hiso
  choose b hb using fun x : X => M.cover (F x)
  let V : X → X → ℂ := fun i x => A (b x) (some i) x * diagonalEquation (b x) (F x)
  have memG (i x : X) (hi : x ∈ (chartAt ℂ i).source) :
      G x ∈ M.domain (some i) := by
    change x ∈ (chartAt ℂ i).source ∧ x ∈ (chartAt ℂ i).source
    exact ⟨hi, hi⟩
  have formula (i : X) (j : Option X) (x : X)
      (hi : x ∈ (chartAt ℂ i).source) (hj : F x ∈ M.domain j) :
      V i x = A j (some i) x * diagonalEquation j (F x) := by
    have he := eA (b x) (some i) j (some i) x (hb x) (memG i x hi) hj (memG i x hi)
    rw [M.self_transition (some i) (G x) (memG i x hi), one_mul] at he
    have hsec : M.transition (b x) j (F x) * diagonalEquation (b x) (F x) =
        diagonalEquation j (F x) :=
      (diagonalLine_section hreg).1.2 (b x) j (F x) (hb x) hj
    dsimp only [V]
    rw [he, mul_assoc, hsec]
  refine ⟨V, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i x hi
    obtain ⟨j, hj⟩ := M.cover (F x)
    have hca := (hA j (some i) x hj (memG i x hi)).1
    have hce : ContinuousAt (fun y => diagonalEquation j (F y)) x :=
      (diagonalEquation_continuousAt j hj).comp cF.continuousAt
    have hni : ∀ᶠ y in 𝓝 x, y ∈ (chartAt ℂ i).source :=
      (chartAt ℂ i).open_source.mem_nhds hi
    have hnj : ∀ᶠ y in 𝓝 x, F y ∈ M.domain j :=
      ((M.open_domain j).preimage cF).mem_nhds hj
    have he : (fun y => A j (some i) y * diagonalEquation j (F y)) =ᶠ[𝓝 x] V i := by
      filter_upwards [hni, hnj] with y hyi hyj
      exact (formula i j y hyi hyj).symm
    change Tendsto (V i) (𝓝 x) (𝓝 (V i x))
    rw [formula i j x hi hj]
    exact (hca.mul hce).tendsto.congr' he
  · intro i j x hi hj
    have he := eA (b x) (some i) (b x) (some j) x (hb x) (memG i x hi)
      (hb x) (memG j x hj)
    rw [M.self_transition (b x) (F x) (hb x), mul_one] at he
    have ht : M.transition (some i) (some j) (G x) =
        deriv (chartAt ℂ j ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) :=
      (diagonalLine_section hreg).2.2 i j x
    rw [← ht]
    dsimp only [V]
    rw [← mul_assoc, he]
  · intro i x hi
    have hn := (hA (b x) (some i) x (hb x) (memG i x hi)).2
    have hz : diagonalEquation (b x) (F x) = 0 ↔ a x = x :=
      (diagonalLine_section hreg).2.1 (b x) (F x) (hb x)
    dsimp only [V]
    rw [mul_eq_zero, or_iff_right hn, hz]
  · intro x hx
    have hs : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
    have hf : F x ∈ M.domain (some x) := by
      change x ∈ (chartAt ℂ x).source ∧ a x ∈ (chartAt ℂ x).source
      rw [hx]
      exact ⟨hs, hs⟩
    refine ⟨A (some x) (some x),
      (hA (some x) (some x) x hf (memG x x hs)).2, ?_⟩
    have hnf : ∀ᶠ y in 𝓝 x, F y ∈ M.domain (some x) :=
      ((M.open_domain (some x)).preimage cF).mem_nhds hf
    filter_upwards [hnf] with y hy
    have hboth : y ∈ (chartAt ℂ x).source ∧ a y ∈ (chartAt ℂ x).source := hy
    exact ⟨(hA (some x) (some x) y hy (memG x y hboth.1)).1,
      formula x (some x) y hboth.1 hy⟩

/-- Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32,
line 2851, uniqueness of marked curve isomorphisms. For a nonidentity
holomorphic comparison map whose graph is homotopic to the diagonal,
transporting the diagonal section produces a continuous tangent field
with precisely the finite fixed set as zeros and positive local indices.
The assertion also applies when the fixed set is empty. -/
theorem positiveIndexTangentFieldOfGraphHomotopy
    [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    (hreg : RegularDiagonalCharts X) (a : X → X) (ha : Continuous a)
    (hol : ∀ x, a x = x → AnalyticAt ℂ
      ((chartAt ℂ x) ∘ a ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    (hgraph : ContinuousMap.Homotopic
      (⟨fun x => (x, a x), continuous_id.prodMk ha⟩ : C(X, X × X))
      (⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩ : C(X, X × X)))
    (hne : a ≠ id) :
    ∃ V : X → X → ℂ, IsContinuousTangentField V ∧
      (∀ i x : X, x ∈ (chartAt ℂ i).source → (V i x = 0 ↔ a x = x)) ∧
      {x : X | V x x = 0}.Finite ∧
      ∀ x : X, V x x = 0 → ∃ d : ℤ, 0 < d ∧ HasTangentIndex V x d := by
  have hiso := (diagonalLine hreg).homotopic_pullbackIso hgraph
  obtain ⟨V, hV, hzero, hlocal⟩ := tangentFieldOfPullbackIso hreg a ha hiso
  obtain ⟨hfin, horder⟩ := finiteFixedPointsWithPositiveOrders a ha hol hne
  refine ⟨V, hV, hzero, ?_, ?_⟩
  · apply hfin.subset
    intro x hx
    exact (hzero x x (mem_chart_source ℂ x)).mp hx
  · intro x hx
    let e := chartAt ℂ x
    have hs : x ∈ e.source := mem_chart_source ℂ x
    have ht : e x ∈ e.target := e.map_source hs
    have hax : a x = x := (hzero x x hs).mp hx
    obtain ⟨b, hb, hnear⟩ := hlocal x hax
    let u : ℂ → ℂ := fun w => b (e.symm w)
    let f : ℂ → ℂ := fun w => e (a (e.symm w)) - w
    let v : ℂ → ℂ := fun w => V x (e.symm w)
    have hu : u (e x) ≠ 0 := by
      dsimp only [u]
      rw [e.left_inv hs]
      exact hb
    have hb' : ∀ᶠ y in 𝓝 (e.symm (e x)), ContinuousAt b y ∧
        V x y = b y * (e (a y) - e y) := by
      rw [e.left_inv hs]
      exact hnear
    have htarget : ∀ᶠ w in 𝓝 (e x), w ∈ e.target :=
      e.open_target.mem_nhds ht
    have hunit : ∀ᶠ w in 𝓝 (e x), ContinuousAt u w ∧ v w = u w * f w := by
      filter_upwards [htarget, (e.symm.continuousAt ht).eventually hb'] with w hw hw'
      refine ⟨hw'.1.comp (e.symm.continuousAt hw), ?_⟩
      dsimp only [v, u, f]
      rw [hw'.2, e.right_inv hw]
    obtain ⟨δ, hδ, hmul⟩ := windingMulLocalUnit hu hunit
    obtain ⟨d, hd, ε, hε, hw⟩ := positiveFixedPointWinding a ha x hax (horder x hax)
    refine ⟨d, hd, min ε δ, lt_min hε hδ, ?_⟩
    intro r hr hrm
    obtain ⟨hre, hrd⟩ := lt_min_iff.mp hrm
    have hw' := hw r hr hre
    exact ⟨fun t => (hw'.1 t).1, hmul r hr hrd d ((hw'.2 d).mpr rfl)⟩

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open Filter
open scoped Topology unitInterval

noncomputable section

/-- A homotopy through nonvanishing functions on a compact space
changes its initial function by a factor admitting a continuous logarithm. -/
private theorem continuousLogRatio {B : Type*} [TopologicalSpace B]
    [CompactSpace B] (F : I × B → ℂ) (hF : Continuous F)
    (hn : ∀ p, F p ≠ 0) :
    ∃ L : B → ℂ, Continuous L ∧
      ∀ x, Complex.exp (L x) * F (0, x) = F (1, x) := by
  let A : I → Prop := fun t => ∃ L : B → ℂ, Continuous L ∧
    ∀ x, Complex.exp (L x) * F (0, x) = F (t, x)
  have near (t : I) : ∀ᶠ u in 𝓝 t, (A t ↔ A u) := by
    have ct : Continuous (fun p : I × B => F (t, p.2)) :=
      hF.comp (continuous_const.prodMk continuous_snd)
    have cr : Continuous (fun p : I × B => F p / F (t, p.2)) :=
      hF.div ct (fun p => hn (t, p.2))
    have hs : ∀ᶠ u in 𝓝 t, ∀ x : B,
        F (u, x) / F (t, x) ∈ Complex.slitPlane := by
      apply ComplexLineAtlas.uniformSlice t
        (fun u x => F (u, x) / F (t, x) ∈ Complex.slitPlane)
      intro x
      apply (Complex.isOpen_slitPlane.preimage cr).mem_nhds
      change F (t, x) / F (t, x) ∈ Complex.slitPlane
      rw [div_self (hn (t, x))]
      exact Complex.one_mem_slitPlane
    filter_upwards [hs] with u hu
    let M : B → ℂ := fun x => Complex.log (F (u, x) / F (t, x))
    have cM : Continuous M := by
      have cq : Continuous (fun x : B => F (u, x) / F (t, x)) :=
        cr.comp (continuous_const.prodMk continuous_id)
      exact continuous_iff_continuousAt.mpr fun x =>
        cq.continuousAt.clog (hu x)
    have eM (x : B) : Complex.exp (M x) * F (t, x) = F (u, x) := by
      dsimp only [M]
      rw [Complex.exp_log (div_ne_zero (hn (u, x)) (hn (t, x))),
        div_mul_cancel₀ _ (hn (t, x))]
    constructor
    · rintro ⟨L, cL, eL⟩
      refine ⟨fun x => M x + L x, cM.add cL, ?_⟩
      intro x
      change Complex.exp (M x + L x) * F (0, x) = F (u, x)
      rw [Complex.exp_add, mul_assoc, eL, eM]
    · rintro ⟨L, cL, eL⟩
      refine ⟨fun x => L x - M x, cL.sub cM, ?_⟩
      intro x
      change Complex.exp (L x - M x) * F (0, x) = F (t, x)
      apply mul_left_cancel₀ (Complex.exp_ne_zero (M x))
      have he : M x + (L x - M x) = L x := by ring
      rw [← mul_assoc, ← Complex.exp_add, he, eL, eM]
  have ho : IsOpen {t | A t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change ∀ᶠ u in 𝓝 t, A u
    filter_upwards [near t] with u hu
    exact hu.mp ht
  have hc : IsClosed {t | A t} := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change ∀ᶠ u in 𝓝 t, ¬ A u
    filter_upwards [near t] with u hu
    exact fun h => ht (hu.mpr h)
  have hcl : IsClopen {t | A t} := by
    constructor <;> first | exact hc | exact ho
  have hzero : A 0 := by
    refine ⟨fun _ => 0, continuous_const, ?_⟩
    intro x
    change Complex.exp 0 * F (0, x) = F (0, x)
    rw [Complex.exp_zero, one_mul]
  have hall : {t | A t} = Set.univ := hcl.eq_univ ⟨0, hzero⟩
  have hone : (1 : I) ∈ {t | A t} := by
    rw [hall]
    exact Set.mem_univ _
  exact hone

/-- Li–Sheng, proof of Theorem 6.32, line 2851, marking uniqueness.
For the index calculation in a coordinate disk, a continuous unit
contributes zero winding and each interior zero contributes its order.
The homotopy contracts the unit to its central value while moving all
zeros to the centre, without crossing the boundary. The empty product
covers a disk containing no zeros. -/
theorem windingOnDiskOfFactorization {z : ℂ} {r : ℝ} (hr : 0 < r)
    (s : Finset ℂ) (d : ℂ → ℕ) (u f : ℂ → ℂ)
    (hu : ∀ w ∈ Metric.closedBall z r, ContinuousAt u w ∧ u w ≠ 0)
    (hs : ∀ a ∈ s, dist a z < r)
    (hf : ∀ w ∈ Metric.sphere z r,
      f w = u w * ∏ a ∈ s, (w - a) ^ d a) :
    HasLoopWinding (fun t => f (coordinateCircle z r t))
      ((∑ a ∈ s, d a : ℕ) : ℤ) := by
  classical
  let D := Metric.sphere z r
  letI : CompactSpace ↥D := isCompact_iff_compactSpace.mp (isCompact_sphere z r)
  let b : I × ↥D → ℂ := fun p => p.2.val
  let v : I × ↥D → ℂ := fun p => (p.1.val : ℂ)
  let g : I × ↥D → ℂ := fun p => z + v p * (b p - z)
  have cb : Continuous b := continuous_subtype_val.comp continuous_snd
  have cv : Continuous v :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have cg : Continuous g := continuous_const.add (cv.mul (cb.sub continuous_const))
  have hv (p : I × ↥D) : ‖v p‖ ≤ 1 := by
    change ‖((p.1.val : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.1.property.1]
    exact p.1.property.2
  have hb (p : I × ↥D) : ‖b p - z‖ = r := by
    rw [← dist_eq_norm]
    exact Metric.mem_sphere.mp p.2.property
  have hg (p : I × ↥D) : g p ∈ Metric.closedBall z r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp only [g]
    rw [add_sub_cancel_left, norm_mul, hb]
    exact mul_le_of_le_one_left hr.le (hv p)
  have cu : Continuous (fun p => u (g p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (hu (g p) (hg p)).1.comp cg.continuousAt
  let q : ℂ → I × ↥D → ℂ := fun a p => b p - z - v p * (a - z)
  have cq (a : ℂ) : Continuous (q a) :=
    (cb.sub continuous_const).sub (cv.mul continuous_const)
  have nq (a : ℂ) (ha : a ∈ s) (p : I × ↥D) : q a p ≠ 0 := by
    have hlt : ‖v p * (a - z)‖ < r := by
      rw [norm_mul]
      apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hv p))
      rw [← dist_eq_norm]
      exact hs a ha
    intro he
    have he' : b p - z = v p * (a - z) := sub_eq_zero.mp he
    rw [← he', hb] at hlt
    exact (lt_irrefl r) hlt
  let F : I × ↥D → ℂ := fun p => u (g p) * ∏ a ∈ s, q a p ^ d a
  have cprod (t : Finset ℂ) :
      Continuous (fun p : I × ↥D => ∏ a ∈ t, q a p ^ d a) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact continuous_const
    | insert a t ha ih =>
      simp only [Finset.prod_insert ha]
      have cp (n : ℕ) : Continuous (fun p => q a p ^ n) := by
        induction n with
        | zero =>
          simp only [pow_zero]
          exact continuous_const
        | succ n hn =>
          simp only [pow_succ]
          exact hn.mul (cq a)
      exact (cp (d a)).mul ih
  have cF : Continuous F := cu.mul (cprod s)
  have nF (p : I × ↥D) : F p ≠ 0 := by
    apply mul_ne_zero (hu (g p) (hg p)).2
    exact Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (nq a ha p)
  obtain ⟨L, cL, eL⟩ := continuousLogRatio F cF nF
  let n := ∑ a ∈ s, d a
  have prodPow (c : ℂ) (t : Finset ℂ) :
      (∏ a ∈ t, c ^ d a) = c ^ (∑ a ∈ t, d a) := by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]
  have Fzero (w : ↥D) : F (0, w) = u z * (w.val - z) ^ n := by
    have h0 : v (0, w) = 0 := Complex.ofReal_zero
    have hbw : b (0, w) = w.val := rfl
    dsimp only [F, g, q, n]
    simp only [h0, hbw, zero_mul, add_zero, sub_zero, prodPow]
  have Fone (w : ↥D) : F (1, w) = f w.val := by
    have h1 : v (1, w) = 1 := Complex.ofReal_one
    have hbw : b (1, w) = w.val := rfl
    have he : z + (w.val - z) = w.val := by ring
    have he' (a : ℂ) : w.val - z - (a - z) = w.val - a := by ring
    rw [hf w.val w.property]
    dsimp only [F, g, q]
    simp only [h1, hbw, one_mul, he, he']
  let p : ℝ → ↥D := fun t => ⟨coordinateCircle z r t,
    Metric.mem_sphere.mpr (coordinateCircleDist z hr t)⟩
  have cpc : Continuous (coordinateCircle z r) :=
    continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)))
  have cp : Continuous p := cpc.subtype_mk _
  have pend : p (2 * Real.pi) = p 0 := by
    apply Subtype.ext
    change coordinateCircle z r (2 * Real.pi) = coordinateCircle z r 0
    dsimp only [coordinateCircle]
    have he : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [he, Complex.exp_two_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have huz : u z ≠ 0 := (hu z (Metric.mem_closedBall_self hr.le)).2
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let M : ℝ → ℂ := fun t => L (p t) + (Complex.log (u z) +
    (n : ℂ) * (Complex.log (r : ℂ) + (t : ℂ) * Complex.I))
  refine ⟨M, ?_, ?_, ?_⟩
  · exact (cL.comp cp).add (continuous_const.add (continuous_const.mul
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))
  · intro t
    have he := eL (p t)
    rw [Fzero, Fone] at he
    have hp : (p t).val - z = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      change coordinateCircle z r t - z = _
      rw [coordinateCircle, add_sub_cancel_left]
    rw [hp] at he
    dsimp only [M]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log huz,
      Complex.exp_nat_mul, Complex.exp_add, Complex.exp_log hrc]
    exact he
  · change M (2 * Real.pi) - M 0 = ((n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    dsimp only [M]
    rw [pend, Complex.ofReal_zero]
    push_cast
    ring

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open Filter
open scoped Topology

noncomputable section

/-- Remove all the prescribed isolated zeros simultaneously. At each
zero the quotient is extended using its local continuous unit and the
product of the other factors. -/
private theorem removeFiniteOrders (D : Set ℂ) (s : Finset ℂ)
    (d : ℂ → ℕ) (f : ℂ → ℂ)
    (hc : ∀ w ∈ D, ContinuousAt f w)
    (hn : ∀ w ∈ D, w ∉ s → f w ≠ 0)
    (hl : ∀ a ∈ s, ∃ b : ℂ → ℂ, ContinuousAt b a ∧ b a ≠ 0 ∧
      ∀ᶠ w in 𝓝 a, f w = (w - a) ^ d a * b w) :
    ∃ u : ℂ → ℂ, (∀ w ∈ D, ContinuousAt u w ∧ u w ≠ 0) ∧
      ∀ w ∉ s, f w = u w * ∏ a ∈ s, (w - a) ^ d a := by
  classical
  let P : Finset ℂ → ℂ → ℂ := fun t w => ∏ a ∈ t, (w - a) ^ d a
  have cP (t : Finset ℂ) : Continuous (P t) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [P, Finset.prod_empty]
      exact continuous_const
    | insert a t ha ih =>
      have cp (n : ℕ) : Continuous (fun w : ℂ => (w - a) ^ n) := by
        induction n with
        | zero =>
          simp only [pow_zero]
          exact continuous_const
        | succ n h =>
          simp only [pow_succ]
          exact h.mul (continuous_id.sub continuous_const)
      have he : P (insert a t) = fun w => (w - a) ^ d a * P t w := by
        funext w
        simp only [P, Finset.prod_insert ha]
      rw [he]
      exact (cp (d a)).mul ih
  have nP (t : Finset ℂ) (w : ℂ) (hw : w ∉ t) : P t w ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    apply pow_ne_zero
    apply sub_ne_zero.mpr
    intro he
    exact hw (he.symm ▸ ha)
  have splitP (a : ℂ) (ha : a ∈ s) (w : ℂ) :
      P s w = (w - a) ^ d a * P (s.erase a) w := by
    calc
      P s w = P (insert a (s.erase a)) w := by rw [Finset.insert_erase ha]
      _ = _ := by simp only [P, Finset.prod_insert (Finset.notMem_erase a s)]
  have units (a : ℂ) : ∃ b : ℂ → ℂ, a ∈ s →
      ContinuousAt b a ∧ b a ≠ 0 ∧
        ∀ᶠ w in 𝓝 a, f w = (w - a) ^ d a * b w := by
    by_cases ha : a ∈ s
    · obtain ⟨b, hb⟩ := hl a ha
      exact ⟨b, fun _ => hb⟩
    · exact ⟨fun _ => 1, fun h => (ha h).elim⟩
  choose b hb using units
  let u : ℂ → ℂ := fun w => if w ∈ s then b w w / P (s.erase w) w
    else f w / P s w
  have off (w : ℂ) (hw : w ∉ s) : u w = f w / P s w := if_neg hw
  have atZero (a : ℂ) (ha : a ∈ s) :
      u a = b a a / P (s.erase a) a := if_pos ha
  refine ⟨u, ?_, ?_⟩
  · intro a haD
    by_cases ha : a ∈ s
    · obtain ⟨cb, nb, hfac⟩ := hb a ha
      have hna : a ∉ s.erase a := Finset.notMem_erase a s
      have near : ∀ᶠ w in 𝓝 a, w ∉ s.erase a :=
        (s.erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds hna
      have he : (fun w => b a w / P (s.erase a) w) =ᶠ[𝓝 a] u := by
        filter_upwards [near, hfac] with w hw hwf
        by_cases hwa : w = a
        · subst w
          exact (atZero a ha).symm
        · have hws : w ∉ s := fun h => hw (Finset.mem_erase.mpr ⟨hwa, h⟩)
          rw [off w hws]
          symm
          rw [div_eq_iff (nP s w hws), hwf, splitP a ha w,
            mul_comm ((w - a) ^ d a) (P (s.erase a) w), ← mul_assoc,
            div_mul_cancel₀ _ (nP (s.erase a) w hw)]
          exact mul_comm _ _
      have cq : ContinuousAt (fun w => b a w / P (s.erase a) w) a :=
        cb.div (cP (s.erase a)).continuousAt (nP (s.erase a) a hna)
      constructor
      · change Tendsto u (𝓝 a) (𝓝 (u a))
        rw [atZero a ha]
        exact cq.tendsto.congr' he
      · rw [atZero a ha]
        exact div_ne_zero nb (nP (s.erase a) a hna)
    · have near : ∀ᶠ w in 𝓝 a, w ∉ s :=
        s.finite_toSet.isClosed.isOpen_compl.mem_nhds ha
      have he : (fun w => f w / P s w) =ᶠ[𝓝 a] u := by
        filter_upwards [near] with w hw
        exact (off w hw).symm
      have cq : ContinuousAt (fun w => f w / P s w) a :=
        (hc a haD).div (cP s).continuousAt (nP s a ha)
      constructor
      · change Tendsto u (𝓝 a) (𝓝 (u a))
        rw [off a ha]
        exact cq.tendsto.congr' he
      · rw [off a ha]
        exact div_ne_zero (hn a haD ha) (nP s a ha)
  · intro w hw
    change f w = u w * P s w
    rw [off w hw, div_mul_cancel₀ _ (nP s w hw)]

/-- Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32,
line 2851, marking uniqueness. A coordinate disk with nonvanishing
boundary and positive local orders has nonnegative boundary winding.
Compactness supplies the finite zero set. The winding is zero precisely
when there are no zeros, including the empty-product case. -/
theorem windingOnDiskOfLocalOrders {z : ℂ} {r : ℝ} (hr : 0 < r)
    (f : ℂ → ℂ)
    (hc : ∀ w ∈ Metric.closedBall z r, ContinuousAt f w)
    (hbd : ∀ w ∈ Metric.sphere z r, f w ≠ 0)
    (hl : ∀ a ∈ Metric.closedBall z r, f a = 0 →
      ∃ (m : ℕ) (b : ℂ → ℂ), 0 < m ∧ ContinuousAt b a ∧ b a ≠ 0 ∧
        ∀ᶠ w in 𝓝 a, f w = (w - a) ^ m * b w) :
    ∃ n : ℕ, HasLoopWinding (fun t => f (coordinateCircle z r t)) (n : ℤ) ∧
      (n = 0 ↔ ∀ w ∈ Metric.closedBall z r, f w ≠ 0) := by
  classical
  let D := Metric.closedBall z r
  have iso (a : ℂ) (ha : a ∈ D) : ∀ᶠ w in 𝓝 a, f w = 0 → w = a := by
    by_cases hfa : f a = 0
    · obtain ⟨m, b, _, cb, nb, hfac⟩ := hl a ha hfa
      filter_upwards [hfac, cb.eventually_ne nb] with w hw hwne
      intro hz
      by_contra hwa
      exact mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hwa)) hwne
        (hw.symm.trans hz)
    · filter_upwards [(hc a ha).eventually_ne hfa] with w hw
      exact fun hz => (hw hz).elim
  let U : ℂ → Set ℂ := fun a => interior {w | f w = 0 → w = a}
  have cover : D ⊆ ⋃ a, U a := by
    intro a ha
    exact Set.mem_iUnion.mpr ⟨a, mem_interior_iff_mem_nhds.mpr (iso a ha)⟩
  have compactD : IsCompact D := isCompact_closedBall z r
  obtain ⟨t, ht⟩ := compactD.elim_finite_subcover U (fun _ => isOpen_interior) cover
  let s := t.filter (fun a => a ∈ D ∧ f a = 0)
  have mem (w : ℂ) : w ∈ s ↔ w ∈ D ∧ f w = 0 := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, ?_⟩
    rintro ⟨hw, hz⟩
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (ht hw)
    obtain ⟨hat, hwa⟩ := Set.mem_iUnion.mp ha
    have he : f w = 0 → w = a := interior_subset hwa
    exact Finset.mem_filter.mpr ⟨(he hz).symm ▸ hat, hw, hz⟩
  have inside (a : ℂ) (ha : a ∈ s) : dist a z < r := by
    obtain ⟨haD, hz⟩ := (mem a).mp ha
    apply lt_of_le_of_ne (Metric.mem_closedBall.mp haD)
    intro he
    exact hbd a (Metric.mem_sphere.mpr he) hz
  have orders (a : ℂ) : ∃ (m : ℕ) (b : ℂ → ℂ), a ∈ s →
      0 < m ∧ ContinuousAt b a ∧ b a ≠ 0 ∧
        ∀ᶠ w in 𝓝 a, f w = (w - a) ^ m * b w := by
    by_cases ha : a ∈ s
    · obtain ⟨haD, hz⟩ := (mem a).mp ha
      obtain ⟨m, b, h⟩ := hl a haD hz
      exact ⟨m, b, fun _ => h⟩
    · exact ⟨0, fun _ => 1, fun h => (ha h).elim⟩
  choose d b hb using orders
  have hn (w : ℂ) (hw : w ∈ D) (hws : w ∉ s) : f w ≠ 0 :=
    fun hz => hws ((mem w).mpr ⟨hw, hz⟩)
  obtain ⟨u, hu, huf⟩ := removeFiniteOrders D s d f hc hn
    (fun a ha => ⟨b a, (hb a ha).2⟩)
  have boundary (w : ℂ) (hw : w ∈ Metric.sphere z r) :
      f w = u w * ∏ a ∈ s, (w - a) ^ d a := by
    apply huf
    intro hws
    exact hbd w hw ((mem w).mp hws).2
  refine ⟨∑ a ∈ s, d a, windingOnDiskOfFactorization hr s d u f hu inside boundary, ?_⟩
  constructor
  · intro hsum w hw hz
    have hws := (mem w).mpr ⟨hw, hz⟩
    have hpos : 0 < ∑ a ∈ s, d a :=
      Finset.sum_pos' (fun a _ => Nat.zero_le (d a)) ⟨w, hws, (hb w hws).1⟩
    exact hpos.ne' hsum
  · intro hfree
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨haD, hz⟩ := (mem a).mp ha
    exact (hfree a haD hz).elim

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open Filter
open scoped Topology ContinuousMap

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The coefficients of a holomorphic cotangent section in the complex
charts. The derivative acts contravariantly on the coefficients. -/
def IsHolomorphicDifferential (ω : X → X → ℂ) : Prop :=
  (∀ i x : X, x ∈ (chartAt ℂ i).source →
    AnalyticAt ℂ (ω i ∘ (chartAt ℂ i).symm) (chartAt ℂ i x)) ∧
  ∀ i j x : X, x ∈ (chartAt ℂ i).source → x ∈ (chartAt ℂ j).source →
    ω j x * deriv (chartAt ℂ j ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) = ω i x

private theorem differentialZeroInChart {ω : X → X → ℂ}
    (hω : IsHolomorphicDifferential ω) (i x : X)
    (hi : x ∈ (chartAt ℂ i).source) : ω i x = 0 ↔ ω x x = 0 := by
  have hx := mem_chart_source ℂ x
  constructor
  · intro h
    rw [← hω.2 x i x hx hi, h, zero_mul]
  · intro h
    rw [← hω.2 i x x hi hx, h, zero_mul]

/-- A nonzero holomorphic differential on a connected surface has a
finite order in every centred coordinate, allowing order zero. -/
theorem differentialLocalFactorization [PreconnectedSpace X]
    {ω : X → X → ℂ} (hω : IsHolomorphicDifferential ω)
    (hn : ∃ y : X, ω y y ≠ 0) (x : X) :
    let e := chartAt ℂ x
    ∃ (m : ℕ) (u : ℂ → ℂ), AnalyticAt ℂ u (e x) ∧ u (e x) ≠ 0 ∧
      ∀ᶠ w in 𝓝 (e x), ω x (e.symm w) = (w - e x) ^ m * u w := by
  let F : Set X := {y | ω y y = 0}
  have alt (y : X) : y ∈ interior F ∨
      ((∀ᶠ t in 𝓝 y, t ∈ F → t = y) ∧
       ∃ (m : ℕ) (u : ℂ → ℂ), AnalyticAt ℂ u (chartAt ℂ y y) ∧
         u (chartAt ℂ y y) ≠ 0 ∧ ∀ᶠ w in 𝓝 (chartAt ℂ y y),
           ω y ((chartAt ℂ y).symm w) = (w - chartAt ℂ y y) ^ m * u w) := by
    let e := chartAt ℂ y
    let f := ω y ∘ e.symm
    have hy : y ∈ e.source := mem_chart_source ℂ y
    have hf : AnalyticAt ℂ f (e y) := hω.1 y y hy
    have hs : ∀ᶠ t in 𝓝 y, t ∈ e.source := e.open_source.mem_nhds hy
    by_cases hz : ∀ᶠ w in 𝓝 (e y), f w = 0
    · left
      apply mem_interior_iff_mem_nhds.mpr
      change ∀ᶠ t in 𝓝 y, ω t t = 0
      filter_upwards [hs, (e.continuousAt hy).eventually hz] with t ht hzt
      apply (differentialZeroInChart hω y t ht).mp
      change ω y (e.symm (e t)) = 0 at hzt
      rw [e.left_inv ht] at hzt
      exact hzt
    · obtain ⟨m, u, hu, hu0, hfac⟩ :=
        hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hz
      have hpow : ∀ᶠ w in 𝓝 (e y), ω y (e.symm w) = (w - e y) ^ m * u w := by
        filter_upwards [hfac] with w hw
        simpa only [f, Function.comp_apply, smul_eq_mul] using hw
      right
      refine ⟨?_, m, u, hu, hu0, hpow⟩
      have hunit := hu.continuousAt.eventually_ne hu0
      filter_upwards [hs, (e.continuousAt hy).eventually hpow,
        (e.continuousAt hy).eventually hunit] with t ht hpt hut
      intro hzt
      have hz' : ω y t = 0 := (differentialZeroInChart hω y t ht).mpr hzt
      rw [e.left_inv ht, hz'] at hpt
      apply e.injOn ht hy
      by_contra hne
      exact mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hne)) hut hpt.symm
  have hclosed : IsClosed (interior F) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hiso := ((alt y).resolve_left hy).1
    change ∀ᶠ t in 𝓝 y, t ∉ interior F
    filter_upwards [hiso] with t ht
    intro hti
    have he : t = y := ht (interior_subset hti)
    exact hy (he ▸ hti)
  have hcl : IsClopen (interior F) := by
    constructor <;> first | exact hclosed | exact isOpen_interior
  have hno : x ∉ interior F := by
    intro hx
    obtain ⟨y, hy⟩ := hn
    have hall : interior F = Set.univ := hcl.eq_univ ⟨x, hx⟩
    have hyi : y ∈ interior F := by rw [hall]; exact Set.mem_univ y
    exact hy (interior_subset hyi)
  exact ((alt x).resolve_left hno).2

/-- Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32,
line 2851, marking uniqueness. Pair the transported graph section with
a holomorphic differential. The resulting scalar is globally defined.
Its zeros are exactly the union of the fixed points and the zeros of
the differential. In each centred chart its local order is a sum of
two nonnegative orders, strictly positive at every zero. -/
theorem scalarOfGraphAndDifferential
    [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    (hreg : RegularDiagonalCharts X) (a : X → X) (ha : Continuous a)
    (hol : ∀ x, a x = x → AnalyticAt ℂ
      ((chartAt ℂ x) ∘ a ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    (hgraph : ContinuousMap.Homotopic
      (⟨fun x => (x, a x), continuous_id.prodMk ha⟩ : C(X, X × X))
      (⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩ : C(X, X × X)))
    (hne : a ≠ id) (ω : X → X → ℂ) (hω : IsHolomorphicDifferential ω)
    (hn : ∃ y : X, ω y y ≠ 0) :
    ∃ f : X → ℂ, Continuous f ∧
      (∀ x : X, f x = 0 ↔ ω x x = 0 ∨ a x = x) ∧
      ∀ x : X, f x = 0 →
        let e := chartAt ℂ x
        ∃ (m : ℕ) (u : ℂ → ℂ), 0 < m ∧ ContinuousAt u (e x) ∧ u (e x) ≠ 0 ∧
          ∀ᶠ w in 𝓝 (e x), f (e.symm w) = (w - e x) ^ m * u w := by
  have hiso := (diagonalLine hreg).homotopic_pullbackIso hgraph
  obtain ⟨V, hV, hzero, hlocal⟩ := tangentFieldOfPullbackIso hreg a ha hiso
  obtain ⟨_, horder⟩ := finiteFixedPointsWithPositiveOrders a ha hol hne
  let f : X → ℂ := fun y => ω y y * V y y
  have rep (i y : X) (hi : y ∈ (chartAt ℂ i).source) :
      f y = ω i y * V i y := by
    have hy := mem_chart_source ℂ y
    change ω y y * V y y = ω i y * V i y
    rw [← hV.2 i y y hi hy, ← mul_assoc, hω.2 i y y hi hy]
  have factors (x : X) :
      let e := chartAt ℂ x
      ∃ (m : ℕ) (u : ℂ → ℂ), ContinuousAt u (e x) ∧ u (e x) ≠ 0 ∧
        ∀ᶠ w in 𝓝 (e x), f (e.symm w) = (w - e x) ^ m * u w := by
    let e := chartAt ℂ x
    have hs : x ∈ e.source := mem_chart_source ℂ x
    have ht : e x ∈ e.target := e.map_source hs
    have htarget : ∀ᶠ w in 𝓝 (e x), w ∈ e.target := e.open_target.mem_nhds ht
    obtain ⟨m, u, cu, nu, pu⟩ := differentialLocalFactorization hω hn x
    have vf : ∃ (d : ℕ) (v : ℂ → ℂ), ContinuousAt v (e x) ∧ v (e x) ≠ 0 ∧
        ∀ᶠ w in 𝓝 (e x), V x (e.symm w) = (w - e x) ^ d * v w := by
      by_cases hx : a x = x
      · obtain ⟨d, c, _, cc, nc, pc⟩ := horder x hx
        obtain ⟨b, nb, hb⟩ := hlocal x hx
        have cb : ContinuousAt b (e.symm (e x)) := by
          rw [e.left_inv hs]
          exact hb.self_of_nhds.1
        have nb' : b (e.symm (e x)) ≠ 0 := by
          rw [e.left_inv hs]
          exact nb
        have hb' : ∀ᶠ y in 𝓝 (e.symm (e x)), ContinuousAt b y ∧
            V x y = b y * (e (a y) - e y) := by
          rw [e.left_inv hs]
          exact hb
        refine ⟨d, fun w => b (e.symm w) * c w,
          (cb.comp (e.symm.continuousAt ht)).mul cc.continuousAt,
          mul_ne_zero nb' nc, ?_⟩
        filter_upwards [htarget, pc, (e.symm.continuousAt ht).eventually hb']
          with w hw hp hb''
        change e (a (e.symm w)) - w = (w - e x) ^ d * c w at hp
        rw [hb''.2, e.right_inv hw, hp]
        ring
      · have cv : ContinuousAt (V x) (e.symm (e x)) :=
          hV.1 x _ (e.map_target ht)
        have nv : V x (e.symm (e x)) ≠ 0 := by
          rw [e.left_inv hs]
          exact fun hz => hx ((hzero x x hs).mp hz)
        refine ⟨0, fun w => V x (e.symm w),
          cv.comp (e.symm.continuousAt ht), nv, ?_⟩
        filter_upwards with w
        rw [pow_zero, one_mul]
    obtain ⟨d, v, cv, nv, pv⟩ := vf
    refine ⟨m + d, fun w => u w * v w, cu.continuousAt.mul cv,
      mul_ne_zero nu nv, ?_⟩
    filter_upwards [htarget, pu, pv] with w hw hu hv
    change ω x (e.symm w) = (w - e x) ^ m * u w at hu
    rw [rep x (e.symm w) (e.map_target hw), hu, hv, pow_add]
    ring
  refine ⟨f, ?_, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    let e := chartAt ℂ x
    have hs : x ∈ e.source := mem_chart_source ℂ x
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hs
    have cw : ContinuousAt (ω x ∘ e.symm) (e x) := (hω.1 x x hs).continuousAt
    have c : ContinuousAt (fun y => ω x (e.symm (e y)) * V x y) x :=
      (cw.comp (e.continuousAt hs)).mul (hV.1 x x hs)
    have he : (fun y => ω x (e.symm (e y)) * V x y) =ᶠ[𝓝 x] f := by
      filter_upwards [hnear] with y hy
      rw [e.left_inv hy, rep x y hy]
    change Tendsto f (𝓝 x) (𝓝 (f x))
    rw [← he.self_of_nhds]
    exact c.tendsto.congr' he
  · intro x
    change ω x x * V x x = 0 ↔ _
    rw [mul_eq_zero, hzero x x (mem_chart_source ℂ x)]
  · intro x hx
    let e := chartAt ℂ x
    have hs : x ∈ e.source := mem_chart_source ℂ x
    obtain ⟨m, u, cu, nu, pu⟩ := factors x
    have hm : 0 < m := by
      apply Nat.pos_of_ne_zero
      intro hm0
      have he : f (e.symm (e x)) = (e x - e x) ^ m * u (e x) := pu.self_of_nhds
      rw [e.left_inv hs, hx, hm0, pow_zero, one_mul] at he
      exact nu he.symm
    exact ⟨m, u, hm, cu, nu, pu⟩

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking


namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open Filter
open scoped Topology

noncomputable section

/-- Positive order with a continuous local unit. -/
private def PositiveScalarOrder (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ (m : ℕ) (b : ℂ → ℂ), 0 < m ∧ ContinuousAt b a ∧ b a ≠ 0 ∧
    ∀ᶠ w in 𝓝 a, f w = (w - a) ^ m * b w

private theorem PositiveScalarOrder.power {f : ℂ → ℂ} {a : ℂ}
    (hf : PositiveScalarOrder f a) {k : ℕ} (hk : 0 < k) :
    PositiveScalarOrder (fun w => f w ^ k) a := by
  obtain ⟨m, b, hm, cb, nb, hb⟩ := hf
  refine ⟨m * k, fun w => b w ^ k, Nat.mul_pos hm hk,
    cb.pow k, pow_ne_zero k nb, ?_⟩
  filter_upwards [hb] with w hw
  rw [hw, mul_pow, pow_mul]

/-- A branch of the nth root need only be continuous at zero to
recover a local factorization of the nth power downstairs. -/
private theorem orderAfterPowerSubstitution {f : ℂ → ℂ} {a : ℂ}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {b : ℂ → ℂ}
    (cb : ContinuousAt b 0) (nb : b 0 ≠ 0)
    (hb : ∀ᶠ t in 𝓝 (0 : ℂ), f (a + t ^ n) = t ^ m * b t) :
    PositiveScalarOrder (fun w => f w ^ n) a := by
  classical
  let root : ℂ → ℂ := fun z => if z = 0 then 0 else
    Complex.exp (Complex.log z / (n : ℂ))
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hroot (z : ℂ) : root z ^ n = z := by
    by_cases hz : z = 0
    · subst z
      simp only [root, if_pos rfl, zero_pow hn.ne']
    · dsimp only [root]
      rw [if_neg hz, ← Complex.exp_nat_mul, mul_comm (n : ℂ),
        div_mul_cancel₀ _ hn', Complex.exp_log hz]
  let t : ℂ → ℂ := fun w => root (w - a)
  have ht (w : ℂ) : t w ^ n = w - a := hroot _
  have hta : t a = 0 := by
    simp [t, root]
  have ct : ContinuousAt t a := by
    change Tendsto t (𝓝 a) (𝓝 (t a))
    rw [hta, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds a (pow_pos hε n)] with w hw
    rw [dist_zero_right]
    apply lt_of_not_ge
    intro hge
    have hle := pow_le_pow_left₀ hε.le hge n
    rw [← norm_pow, ht, ← dist_eq_norm] at hle
    exact (not_lt_of_ge hle) (Metric.mem_ball.mp hw)
  have cb' : ContinuousAt b (t a) := by rw [hta]; exact cb
  have nb' : b (t a) ≠ 0 := by rw [hta]; exact nb
  have hb' : ∀ᶠ z in 𝓝 (t a), f (a + z ^ n) = z ^ m * b z := by
    rw [hta]
    exact hb
  refine ⟨m, fun w => b (t w) ^ n, hm, (cb'.comp ct).pow n,
    pow_ne_zero n nb', ?_⟩
  filter_upwards [ct.eventually hb'] with w hw
  have he : a + t w ^ n = w := by rw [ht]; ring
  rw [he] at hw
  rw [hw, mul_pow, ← pow_mul, Nat.mul_comm m n, pow_mul, ht]

/-- On a compact disk a single positive power suffices for all
local factorizations, even when the ramification indices vary. -/
private theorem commonPowerOnDisk {f : ℂ → ℂ} (cf : Continuous f)
    (hl : ∀ a : ℂ, f a = 0 → ∃ (n m : ℕ) (b : ℂ → ℂ),
      0 < n ∧ 0 < m ∧ ContinuousAt b 0 ∧ b 0 ≠ 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), f (a + t ^ n) = t ^ m * b t)
    (r : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ a ∈ Metric.closedBall (0 : ℂ) r,
      f a = 0 → PositiveScalarOrder (fun w => f w ^ k) a := by
  classical
  have localPower (a : ℂ) : ∃ n : ℕ, 0 < n ∧
      ∀ᶠ w in 𝓝 a, f w = 0 → PositiveScalarOrder (fun z => f z ^ n) w := by
    by_cases ha : f a = 0
    · obtain ⟨n, m, b, hn, hm, cb, nb, hb⟩ := hl a ha
      have ho := orderAfterPowerSubstitution hn hm cb nb hb
      obtain ⟨d, u, hd, cu, nu, hu⟩ := ho
      refine ⟨n, hn, ?_⟩
      filter_upwards [hu, cu.eventually_ne nu] with w hw hwu
      intro hz
      have hwa : w = a := by
        by_contra hne
        have hnon := mul_ne_zero (pow_ne_zero d (sub_ne_zero.mpr hne)) hwu
        change f w ^ n = (w - a) ^ d * u w at hw
        rw [hz, zero_pow hn.ne'] at hw
        exact hnon hw.symm
      subst w
      exact ⟨d, u, hd, cu, nu, hu⟩
    · refine ⟨1, Nat.zero_lt_one, ?_⟩
      filter_upwards [cf.continuousAt.eventually_ne ha] with w hw
      exact fun hz => (hw hz).elim
  choose N hN hnear using localPower
  let U : ℂ → Set ℂ := fun a => interior {w | f w = 0 →
    PositiveScalarOrder (fun z => f z ^ N a) w}
  have cover : Metric.closedBall (0 : ℂ) r ⊆ ⋃ a, U a := by
    intro a _
    exact Set.mem_iUnion.mpr ⟨a, mem_interior_iff_mem_nhds.mpr (hnear a)⟩
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : ℂ) r).elim_finite_subcover
    U (fun _ => isOpen_interior) cover
  have combine (t : Finset ℂ) : ∃ k : ℕ, 0 < k ∧
      ∀ a ∈ t, ∀ w ∈ U a, f w = 0 →
        PositiveScalarOrder (fun z => f z ^ k) w := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨1, Nat.zero_lt_one, ?_⟩
      intro a ha
      exact (Finset.notMem_empty a ha).elim
    | insert a t _ ih =>
      obtain ⟨k, hk, hk'⟩ := ih
      refine ⟨N a * k, Nat.mul_pos (hN a) hk, ?_⟩
      intro y hy w hw hz
      rcases Finset.mem_insert.mp hy with hya | hyt
      · subst y
        have ho : f w = 0 → PositiveScalarOrder (fun z => f z ^ N a) w :=
          interior_subset hw
        have hp := (ho hz).power hk
        simpa only [pow_mul] using hp
      · have hp := (hk' y hyt w hw hz).power (hN a)
        rw [Nat.mul_comm (N a) k]
        simpa only [pow_mul] using hp
  obtain ⟨k, hk, hk'⟩ := combine s
  refine ⟨k, hk, ?_⟩
  intro a ha hz
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs ha)
  obtain ⟨hys, hay⟩ := Set.mem_iUnion.mp hy
  exact hk' y hys a hay hz

/-- Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32,
line 2851, marking uniqueness. For a scalar on the sphere expressed
in the finite plane, a nonzero limiting unit at infinity forces zero
boundary winding. Positive orders remain obstructed when they can be
read only after local power substitutions, as for products over the
sheets of a branched map. -/
theorem noPositiveZerosAfterPowerSubstitution (f : ℂ → ℂ)
    (cf : Continuous f)
    (hinfty : ∃ (R : ℝ) (c : ℂ), c ≠ 0 ∧ ∀ w : ℂ, R ≤ ‖w‖ →
      f w ≠ 0 ∧ f w / c ∈ Complex.slitPlane)
    (hl : ∀ a : ℂ, f a = 0 → ∃ (n m : ℕ) (b : ℂ → ℂ),
      0 < n ∧ 0 < m ∧ ContinuousAt b 0 ∧ b 0 ≠ 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), f (a + t ^ n) = t ^ m * b t) :
    ∀ w : ℂ, f w ≠ 0 := by
  obtain ⟨R, c, nc, hout⟩ := hinfty
  intro w hw
  let r := max (max R ‖w‖) 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR : R ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hwD : w ∈ Metric.closedBall (0 : ℂ) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨k, hk, hlocal⟩ := commonPowerOnDisk cf hl r
  let g : ℂ → ℂ := fun z => f z ^ k
  have cg : Continuous g := cf.pow k
  have hbd (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) r) : g z ≠ 0 := by
    have he := Metric.mem_sphere.mp hz
    rw [dist_zero_right] at he
    exact pow_ne_zero k (hout z (he.symm ▸ hR)).1
  have horders (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) r)
      (hgz : g z = 0) : PositiveScalarOrder g z := by
    apply hlocal z hz
    by_contra hn
    exact pow_ne_zero k hn hgz
  obtain ⟨d, hd, hfree⟩ := windingOnDiskOfLocalOrders hr g
    (fun _ _ => cg.continuousAt) hbd horders
  let p := coordinateCircle 0 r
  have cp : Continuous p :=
    continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)))
  have hp (t : ℝ) : f (p t) ≠ 0 ∧ f (p t) / c ∈ Complex.slitPlane := by
    have he : dist (p t) 0 = r := coordinateCircleDist 0 hr t
    rw [dist_zero_right] at he
    exact hout (p t) (he.symm ▸ hR)
  have pend : p (2 * Real.pi) = p 0 := by
    dsimp only [p, coordinateCircle]
    have he : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [he, Complex.exp_two_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have clog : Continuous (fun t => Complex.log (f (p t) / c)) := by
    have cq : Continuous (fun t => f (p t) / c) :=
      (cf.comp cp).div continuous_const (fun _ => nc)
    exact continuous_iff_continuousAt.mpr fun t =>
      cq.continuousAt.clog (hp t).2
  have hzero : HasLoopWinding (fun t => g (coordinateCircle 0 r t)) 0 := by
    let L : ℝ → ℂ := fun t => (k : ℂ) *
      (Complex.log c + Complex.log (f (p t) / c))
    refine ⟨L, continuous_const.mul (continuous_const.add clog), ?_, ?_⟩
    · intro t
      change Complex.exp (L t) = f (p t) ^ k
      dsimp only [L]
      rw [Complex.exp_nat_mul, Complex.exp_add, Complex.exp_log nc,
        Complex.exp_log (div_ne_zero (hp t).1 nc), mul_comm c, div_mul_cancel₀ _ nc]
    · dsimp only [L]
      rw [pend, sub_self, Int.cast_zero, zero_mul]
  have hd0 : (d : ℤ) = 0 := hd.unique hzero
  have hd' : d = 0 := by exact_mod_cast hd0
  apply hfree.mp hd' w hwD
  change f w ^ k = 0
  rw [hw, zero_pow hk.ne']

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open Filter
open scoped Topology

noncomputable section

/-- Continuity descends through a positive power map at its branch value.
Only the norm of a root matters, so no continuous choice off zero is needed. -/
private theorem continuousAtOfPowerSubstitution {G : ℂ → ℂ} {a : ℂ}
    {n : ℕ} (hn : 0 < n)
    (hc : ContinuousAt (fun t : ℂ => G (a + t ^ n)) 0) :
    ContinuousAt G a := by
  change Tendsto (fun t : ℂ => G (a + t ^ n)) (𝓝 0)
    (𝓝 (G (a + (0 : ℂ) ^ n))) at hc
  rw [zero_pow hn.ne', add_zero] at hc
  change Tendsto G (𝓝 a) (𝓝 (G a))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : ∀ᶠ t : ℂ in 𝓝 0, dist (G (a + t ^ n)) (G a) < ε :=
    Metric.tendsto_nhds.mp hc ε hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [Metric.ball_mem_nhds a (pow_pos hδ n)] with w hw
  have hex : ∃ t : ℂ, t ^ n = w - a := by
    by_cases hz : w - a = 0
    · exact ⟨0, by rw [zero_pow hn.ne', hz]⟩
    · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      refine ⟨Complex.exp (Complex.log (w - a) / (n : ℂ)), ?_⟩
      rw [← Complex.exp_nat_mul, mul_comm (n : ℂ),
        div_mul_cancel₀ _ hn', Complex.exp_log hz]
  obtain ⟨t, ht⟩ := hex
  have htδ : t ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    apply lt_of_not_ge
    intro hge
    have hle := pow_le_pow_left₀ hδ.le hge n
    rw [← norm_pow, ht, ← dist_eq_norm] at hle
    exact (not_lt_of_ge hle) (Metric.mem_ball.mp hw)
  have hdist : dist (G (a + t ^ n)) (G a) < ε := hsub htδ
  have heq : a + t ^ n = w := by rw [ht]; ring
  rw [heq] at hdist
  exact hdist

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Pulling a scalar with positive local orders back along a nonconstant
analytic branch multiplies its local order by the order of the branch.
At a point outside the zero set the order is zero. -/
private theorem scalarAlongBranch (f : X → ℂ) (cf : Continuous f)
    (hf : ∀ x : X, f x = 0 →
      let e := chartAt ℂ x
      ∃ (m : ℕ) (u : ℂ → ℂ), 0 < m ∧ ContinuousAt u (e x) ∧ u (e x) ≠ 0 ∧
        ∀ᶠ w in 𝓝 (e x), f (e.symm w) = (w - e x) ^ m * u w)
    (y : ℂ → X) (cy : ContinuousAt y 0)
    (hy : AnalyticAt ℂ ((chartAt ℂ (y 0)) ∘ y) 0)
    (hne : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), y t = y 0) :
    ∃ (d : ℕ) (b : ℂ → ℂ), ContinuousAt b 0 ∧ b 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), f (y t) = t ^ d * b t := by
  by_cases hz : f (y 0) = 0
  · let x := y 0
    let e := chartAt ℂ x
    let q : ℂ → ℂ := e ∘ y
    have hs : x ∈ e.source := mem_chart_source ℂ x
    have near : ∀ᶠ t in 𝓝 (0 : ℂ), y t ∈ e.source :=
      cy.eventually (show ∀ᶠ v in 𝓝 (y 0), v ∈ e.source from
        e.open_source.mem_nhds hs)
    have hq : AnalyticAt ℂ q 0 := hy
    have hq0 : q 0 = e x := rfl
    obtain ⟨m, u, _, cu, nu, hu⟩ := hf x hz
    rcases coincidenceGerm (f := q) (g := fun _ => e x) hq
        analyticAt_const hq0 with he | ho
    · exfalso
      apply hne
      filter_upwards [near, he] with t ht het
      exact e.injOn ht hs het
    · obtain ⟨l, v, _, cv, nv, hv⟩ := ho
      have cu' : ContinuousAt u (q 0) := cu
      have nu' : u (q 0) ≠ 0 := nu
      have hu' : ∀ᶠ w in 𝓝 (q 0), f (e.symm w) = (w - e x) ^ m * u w := hu
      refine ⟨l * m, fun t => v t ^ m * u (q t),
        (cv.continuousAt.pow m).mul (cu'.comp hq.continuousAt),
        mul_ne_zero (pow_ne_zero m nv) nu', ?_⟩
      filter_upwards [near, hv, hq.continuousAt.eventually hu'] with t ht hvt hut
      have he : e.symm (q t) = y t := e.left_inv ht
      have hv' : q t - e x = (t - 0) ^ l * v t := hvt.1
      rw [he, hv', sub_zero, mul_pow, ← pow_mul, mul_assoc] at hut
      exact hut
  · refine ⟨0, fun t => f (y t), cf.continuousAt.comp cy, hz, ?_⟩
    filter_upwards with t
    rw [pow_zero, one_mul]

/-- Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32,
line 2851, marking uniqueness. For the scalar obtained by pairing the
transported graph section with a differential, consider its product over
the sheets of a projection. A common power substitution resolves the
local branches. The product descends continuously and has positive order
after substitution at every zero, including over a branch value. The
finite index set allows repeated sheets above the central value. -/
theorem finiteBranchProductAt {ι : Type*}
    (f : X → ℂ) (cf : Continuous f)
    (hf : ∀ x : X, f x = 0 →
      let e := chartAt ℂ x
      ∃ (m : ℕ) (u : ℂ → ℂ), 0 < m ∧ ContinuousAt u (e x) ∧ u (e x) ≠ 0 ∧
        ∀ᶠ w in 𝓝 (e x), f (e.symm w) = (w - e x) ^ m * u w)
    (π : X → ℂ) (G : ℂ → ℂ) (a : ℂ) {n : ℕ} (hn : 0 < n)
    (s : Finset ι) (y : ι → ℂ → X)
    (cy : ∀ i ∈ s, ContinuousAt (y i) 0)
    (hy : ∀ i ∈ s, AnalyticAt ℂ ((chartAt ℂ (y i 0)) ∘ y i) 0)
    (hπ : ∀ i ∈ s, ∀ᶠ t in 𝓝 (0 : ℂ), π (y i t) = a + t ^ n)
    (hG : ∀ᶠ t in 𝓝 (0 : ℂ), G (a + t ^ n) = ∏ i ∈ s, f (y i t)) :
    ContinuousAt G a ∧
      (G a ≠ 0 ↔ ∀ i ∈ s, f (y i 0) ≠ 0) ∧
      (G a = 0 → ∃ (m : ℕ) (b : ℂ → ℂ), 0 < m ∧ ContinuousAt b 0 ∧
        b 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ), G (a + t ^ n) = t ^ m * b t) := by
  classical
  have nonconstant (i : ι) (hi : i ∈ s) :
      ¬ ∀ᶠ t in 𝓝 (0 : ℂ), y i t = y i 0 := by
    intro he
    have hzero := (hπ i hi).self_of_nhds
    rw [zero_pow hn.ne', add_zero] at hzero
    have he' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), y i t = y i 0 :=
      he.filter_mono nhdsWithin_le_nhds
    have hp' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), π (y i t) = a + t ^ n :=
      (hπ i hi).filter_mono nhdsWithin_le_nhds
    have hneq : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
    obtain ⟨t, ht, hp, ht0⟩ := (he'.and (hp'.and hneq)).exists
    rw [ht, hzero] at hp
    have hz : t ^ n = 0 := add_left_cancel (hp.symm.trans (add_zero a).symm)
    exact pow_ne_zero n ht0 hz
  have factors (u : Finset ι) : u ⊆ s →
      ∃ (m : ℕ) (b : ℂ → ℂ), ContinuousAt b 0 ∧ b 0 ≠ 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), (∏ i ∈ u, f (y i t)) = t ^ m * b t := by
    induction u using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨0, fun _ => 1, continuousAt_const, one_ne_zero, ?_⟩
      filter_upwards with t
      rw [Finset.prod_empty, pow_zero, one_mul]
    | insert i u hi ih =>
      intro hsub
      have his : i ∈ s := hsub (Finset.mem_insert_self i u)
      have hus : u ⊆ s := fun j hj => hsub (Finset.mem_insert_of_mem hj)
      obtain ⟨d, v, cv, nv, hv⟩ := scalarAlongBranch f cf hf (y i)
        (cy i his) (hy i his) (nonconstant i his)
      obtain ⟨m, b, cb, nb, hb⟩ := ih hus
      refine ⟨d + m, fun t => v t * b t, cv.mul cb, mul_ne_zero nv nb, ?_⟩
      filter_upwards [hv, hb] with t hvt hbt
      rw [Finset.prod_insert hi, hvt, hbt, pow_add]
      ring
  obtain ⟨m, b, cb, nb, hb⟩ := factors s (fun _ h => h)
  have hfac : ∀ᶠ t in 𝓝 (0 : ℂ), G (a + t ^ n) = t ^ m * b t := by
    filter_upwards [hG, hb] with t ht hbt
    exact ht.trans hbt
  have cp : ContinuousAt (fun t : ℂ => t ^ m * b t) 0 :=
    (continuousAt_id.pow m).mul cb
  have cG : ContinuousAt (fun t : ℂ => G (a + t ^ n)) 0 := by
    change Tendsto (fun t : ℂ => G (a + t ^ n)) (𝓝 0)
      (𝓝 (G (a + (0 : ℂ) ^ n)))
    rw [hfac.self_of_nhds]
    have he : (fun t : ℂ => t ^ m * b t) =ᶠ[𝓝 0]
        (fun t : ℂ => G (a + t ^ n)) := by
      filter_upwards [hfac] with t ht
      exact ht.symm
    exact cp.tendsto.congr' he
  refine ⟨continuousAtOfPowerSubstitution hn cG, ?_, ?_⟩
  · have he := hG.self_of_nhds
    rw [zero_pow hn.ne', add_zero] at he
    rw [he, Finset.prod_ne_zero_iff]
  · intro hz
    have hm : 0 < m := by
      apply Nat.pos_of_ne_zero
      intro hm0
      have he := hfac.self_of_nhds
      rw [zero_pow hn.ne', add_zero, hz, hm0, pow_zero, one_mul] at he
      exact nb he.symm
    exact ⟨m, b, hm, cb, nb, hfac⟩

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open Filter
open scoped Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Constant linear combinations preserve the cotangent transition law. -/
theorem differentialLinearCombination {ω η : X → X → ℂ}
    (hω : IsHolomorphicDifferential ω) (hη : IsHolomorphicDifferential η)
    (c d : ℂ) :
    IsHolomorphicDifferential (fun i x => c * ω i x + d * η i x) := by
  constructor
  · intro i x hi
    have hc : AnalyticAt ℂ (fun _ : ℂ => c) (chartAt ℂ i x) := analyticAt_const
    have hd : AnalyticAt ℂ (fun _ : ℂ => d) (chartAt ℂ i x) := analyticAt_const
    exact (hc.mul (hω.1 i x hi)).add (hd.mul (hη.1 i x hi))
  · intro i j x hi hj
    rw [add_mul, mul_assoc, mul_assoc d, hω.2 i j x hi hj, hη.2 i j x hi hj]

/-- A nonzero holomorphic differential has finitely many zeros on a
compact connected curve and cannot vanish on any neighborhood. -/
theorem differentialFiniteZeros [CompactSpace X] [PreconnectedSpace X]
    {ω : X → X → ℂ} (hω : IsHolomorphicDifferential ω)
    (hn : ∃ y : X, ω y y ≠ 0) :
    {x : X | ω x x = 0}.Finite ∧
      ∀ x : X, ¬ ∀ᶠ y in 𝓝 x, ω y y = 0 := by
  have iso (x : X) : ∀ᶠ y in 𝓝 x, ω y y = 0 → y = x := by
    let e := chartAt ℂ x
    have hs : x ∈ e.source := mem_chart_source ℂ x
    obtain ⟨m, u, hu, nu, hf⟩ := differentialLocalFactorization hω hn x
    have near : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hs
    filter_upwards [near, (e.continuousAt hs).eventually hf,
      (e.continuousAt hs).eventually (hu.continuousAt.eventually_ne nu)]
      with y hy hfy huy
    intro hz
    have hz' : ω x y = 0 := (differentialZeroInChart hω x y hy).mpr hz
    change ω x (e.symm (e y)) = (e y - e x) ^ m * u (e y) at hfy
    rw [e.left_inv hy, hz'] at hfy
    apply e.injOn hy hs
    by_contra hne
    exact mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hne)) huy hfy.symm
  constructor
  · let U : X → Set X := fun x => interior {y | ω y y = 0 → y = x}
    have cover : Set.univ ⊆ ⋃ x, U x := by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (iso x)⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
      (fun _ => isOpen_interior) cover
    apply s.finite_toSet.subset
    intro y hy
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
    obtain ⟨hxs, hyx⟩ := Set.mem_iUnion.mp hx
    have he : ω y y = 0 → y = x := interior_subset hyx
    exact (he hy).symm ▸ hxs
  · intro x hz
    let e := chartAt ℂ x
    have hs : x ∈ e.source := mem_chart_source ℂ x
    have ht : e x ∈ e.target := e.map_source hs
    have he : ∀ᶠ y in 𝓝 x, y = x := by
      filter_upwards [iso x, hz] with y hy hyz
      exact hy hyz
    have he' : ∀ᶠ y in 𝓝 (e.symm (e x)), y = x := by
      rw [e.left_inv hs]
      exact he
    have ht' : ∀ᶠ w in 𝓝 (e x), w ∈ e.target := e.open_target.mem_nhds ht
    have hw : ∀ᶠ w in 𝓝 (e x), w = e x := by
      filter_upwards [ht', (e.symm.continuousAt ht).eventually he'] with w hw hew
      exact (e.right_inv hw).symm.trans (congrArg e hew)
    have hw' : ∀ᶠ w in 𝓝[≠] (e x), w = e x :=
      hw.filter_mono nhdsWithin_le_nhds
    have hne : ∀ᶠ w in 𝓝[≠] (e x), w ≠ e x := self_mem_nhdsWithin
    obtain ⟨w, hew, hnw⟩ := (hw'.and hne).exists
    exact hnw hew

/-- Cancel the common order of two differentials at a point. The
remaining analytic coefficients represent the same projective ratio
on a whole neighborhood, including the original common zeros. -/
private theorem cancelDifferentialOrders [PreconnectedSpace X]
    {ω η : X → X → ℂ} (hω : IsHolomorphicDifferential ω)
    (hη : IsHolomorphicDifferential η)
    (nω : ∃ y : X, ω y y ≠ 0) (nη : ∃ y : X, η y y ≠ 0) (x : X) :
    ∃ u v : ℂ → ℂ, AnalyticAt ℂ u (chartAt ℂ x x) ∧
      AnalyticAt ℂ v (chartAt ℂ x x) ∧
      (u (chartAt ℂ x x) ≠ 0 ∨ v (chartAt ℂ x x) ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, ω y y * v (chartAt ℂ x y) = η y y * u (chartAt ℂ x y) := by
  let e := chartAt ℂ x
  have hs : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨m, u, hu, nu, fu⟩ := differentialLocalFactorization hω nω x
  obtain ⟨n, v, hv, nv, fv⟩ := differentialLocalFactorization hη nη x
  let k := min m n
  let U : ℂ → ℂ := fun w => (w - e x) ^ (m - k) * u w
  let V : ℂ → ℂ := fun w => (w - e x) ^ (n - k) * v w
  have hpow (j : ℕ) : AnalyticAt ℂ (fun w : ℂ => (w - e x) ^ j) (e x) := by
    induction j with
    | zero =>
      simp only [pow_zero]
      exact analyticAt_const
    | succ j ih =>
      simp only [pow_succ]
      have hc : AnalyticAt ℂ (fun _ : ℂ => e x) (e x) := analyticAt_const
      exact ih.mul (analyticAt_id.sub hc)
  have hU : AnalyticAt ℂ U (e x) := (hpow (m - k)).mul hu
  have hV : AnalyticAt ℂ V (e x) := (hpow (n - k)).mul hv
  refine ⟨U, V, hU, hV, ?_, ?_⟩
  · rcases le_total m n with hmn | hnm
    · left
      have hk : k = m := min_eq_left hmn
      change U (e x) ≠ 0
      dsimp only [U]
      rw [hk, Nat.sub_self, pow_zero, one_mul]
      exact nu
    · right
      have hk : k = n := min_eq_right hnm
      change V (e x) ≠ 0
      dsimp only [V]
      rw [hk, Nat.sub_self, pow_zero, one_mul]
      exact nv
  · have hkm : k ≤ m := min_le_left _ _
    have hkn : k ≤ n := min_le_right _ _
    have hexp : m + (n - k) = n + (m - k) := by omega
    have near : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hs
    filter_upwards [near, (e.continuousAt hs).eventually fu,
      (e.continuousAt hs).eventually fv] with y hy huy hvy
    change ω x (e.symm (e y)) = (e y - e x) ^ m * u (e y) at huy
    change η x (e.symm (e y)) = (e y - e x) ^ n * v (e y) at hvy
    rw [e.left_inv hy] at huy hvy
    have cross : ω x y * V (e y) = η x y * U (e y) := by
      rw [huy, hvy]
      dsimp only [U, V]
      calc
        _ = (e y - e x) ^ (m + (n - k)) * (u (e y) * v (e y)) := by
          rw [pow_add]
          ring
        _ = (e y - e x) ^ (n + (m - k)) * (u (e y) * v (e y)) := by rw [hexp]
        _ = _ := by rw [pow_add]; ring
    change ω y y * V (e y) = η y y * U (e y)
    rw [← hω.2 y x y (mem_chart_source ℂ y) hy,
      ← hη.2 y x y (mem_chart_source ℂ y) hy,
      mul_right_comm (ω x y) _ (V (e y)),
      mul_right_comm (η x y) _ (U (e y)), cross]

/-- Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32,
line 2851, marking uniqueness. Two independent holomorphic differentials
define a projection to the projective line. The pair A,B gives homogeneous
coordinates, with analytic local representatives after cancellation of
common zeros. Every projective fiber is finite, including the pole fiber. -/
theorem reducedDifferentialPencil [CompactSpace X] [PreconnectedSpace X]
    {ω η : X → X → ℂ} (hω : IsHolomorphicDifferential ω)
    (hη : IsHolomorphicDifferential η)
    (hind : ∀ c d : ℂ, c ≠ 0 ∨ d ≠ 0 → ∃ x : X, c * ω x x + d * η x x ≠ 0) :
    ∃ A B : X → ℂ,
      (∀ x, A x ≠ 0 ∨ B x ≠ 0) ∧
      (∀ x, ω x x * B x = η x x * A x) ∧
      (∀ x : X, ∃ u v : ℂ → ℂ, AnalyticAt ℂ u (chartAt ℂ x x) ∧
        AnalyticAt ℂ v (chartAt ℂ x x) ∧
        (u (chartAt ℂ x x) ≠ 0 ∨ v (chartAt ℂ x x) ≠ 0) ∧
        ∀ᶠ y in 𝓝 x, A y * v (chartAt ℂ x y) = B y * u (chartAt ℂ x y)) ∧
      ∀ c d : ℂ, c ≠ 0 ∨ d ≠ 0 → {x : X | c * A x + d * B x = 0}.Finite := by
  classical
  have nω : ∃ y : X, ω y y ≠ 0 := by
    obtain ⟨y, hy⟩ := hind 1 0 (Or.inl one_ne_zero)
    exact ⟨y, by simpa only [one_mul, zero_mul, add_zero] using hy⟩
  have nη : ∃ y : X, η y y ≠ 0 := by
    obtain ⟨y, hy⟩ := hind 0 1 (Or.inr one_ne_zero)
    exact ⟨y, by simpa only [one_mul, zero_mul, zero_add] using hy⟩
  have dense := (differentialFiniteZeros hω nω).2
  choose u v hu hv huv hr using cancelDifferentialOrders hω hη nω nη
  let A : X → ℂ := fun x => u x (chartAt ℂ x x)
  let B : X → ℂ := fun x => v x (chartAt ℂ x x)
  have nonzero (x : X) : A x ≠ 0 ∨ B x ≠ 0 := huv x
  have prop (x : X) : ω x x * B x = η x x * A x := (hr x).self_of_nhds
  refine ⟨A, B, nonzero, prop, ?_, ?_⟩
  · intro x
    let e := chartAt ℂ x
    have hs : x ∈ e.source := mem_chart_source ℂ x
    refine ⟨u x, v x, hu x, hv x, huv x, ?_⟩
    let S : Set X := {z | ω z z * v x (e z) = η z z * u x (e z)}
    have hx : x ∈ interior S := mem_interior_iff_mem_nhds.mpr (hr x)
    have near : ∀ᶠ y in 𝓝 x, y ∈ interior S := isOpen_interior.mem_nhds hx
    have dom : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hs
    filter_upwards [near, dom,
      (e.continuousAt hs).eventually (hu x).eventually_analyticAt,
      (e.continuousAt hs).eventually (hv x).eventually_analyticAt]
      with y hy hys huy hvy
    let p : X → ℂ := fun z => u y (chartAt ℂ y z)
    let q : X → ℂ := fun z => v y (chartAt ℂ y z)
    let D : X → ℂ := fun z => p z * v x (e z) - q z * u x (e z)
    have cp : ContinuousAt p y :=
      (hu y).continuousAt.comp ((chartAt ℂ y).continuousAt (mem_chart_source ℂ y))
    have cq : ContinuousAt q y :=
      (hv y).continuousAt.comp ((chartAt ℂ y).continuousAt (mem_chart_source ℂ y))
    have cD : ContinuousAt D y :=
      (cp.mul (hvy.continuousAt.comp (e.continuousAt hys))).sub
        (cq.mul (huy.continuousAt.comp (e.continuousAt hys)))
    change p y * v x (e y) = q y * u x (e y)
    apply sub_eq_zero.mp
    change D y = 0
    by_contra hne
    apply dense y
    have hnear : ∀ᶠ z in 𝓝 y, z ∈ S := mem_interior_iff_mem_nhds.mp hy
    filter_upwards [hnear, hr y, cD.eventually_ne hne] with z hz hpz hnz
    have h₁ : ω z z * q z = η z z * p z := hpz
    have h₂ : ω z z * v x (e z) = η z z * u x (e z) := hz
    have hmul : ω z z * D z = 0 := by
      calc
        ω z z * D z = p z * (ω z z * v x (e z)) -
            (ω z z * q z) * u x (e z) := by dsimp only [D]; ring
        _ = 0 := by rw [h₁, h₂]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hnz
  · intro c d hcd
    have hf := (differentialFiniteZeros
      (differentialLinearCombination hω hη c d) (hind c d hcd)).1
    apply hf.subset
    intro x hx
    change c * A x + d * B x = 0 at hx
    change c * ω x x + d * η x x = 0
    rcases nonzero x with ha | hb
    · apply mul_right_cancel₀ ha
      rw [zero_mul]
      calc
        (c * ω x x + d * η x x) * A x =
            (c * A x + d * B x) * ω x x := by
          rw [add_mul, mul_assoc d, ← prop x]
          ring
        _ = 0 := by rw [hx, zero_mul]
    · apply mul_right_cancel₀ hb
      rw [zero_mul]
      calc
        (c * ω x x + d * η x x) * B x =
            (c * A x + d * B x) * η x x := by
          rw [add_mul, mul_assoc c, prop x]
          ring
        _ = 0 := by rw [hx, zero_mul]

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open Filter
open scoped Topology ContinuousMap

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Homogeneous coordinates of a map to the projective line, with
analytic local representatives and finite fibers in both affine charts. -/
def IsFinitePencil (A B : X → ℂ) : Prop :=
  (∀ x, A x ≠ 0 ∨ B x ≠ 0) ∧
  (∀ x : X, ∃ u v : ℂ → ℂ, AnalyticAt ℂ u (chartAt ℂ x x) ∧
    AnalyticAt ℂ v (chartAt ℂ x x) ∧
    (u (chartAt ℂ x x) ≠ 0 ∨ v (chartAt ℂ x x) ≠ 0) ∧
    ∀ᶠ y in 𝓝 x, A y * v (chartAt ℂ x y) = B y * u (chartAt ℂ x y)) ∧
  ∀ c d : ℂ, c ≠ 0 ∨ d ≠ 0 → {x : X | c * A x + d * B x = 0}.Finite

/-- A change of homogeneous coordinates moves the fiber at infinity
away from any prescribed finite set. This also covers points where the
original first homogeneous coordinate vanishes. -/
theorem IsFinitePencil.movePoles {A B : X → ℂ} (h : IsFinitePencil A B)
    {S : Set X} (hS : S.Finite) :
    ∃ c : ℂ, IsFinitePencil A (fun x => B x + c * A x) ∧
      ∀ x ∈ S, B x + c * A x ≠ 0 := by
  obtain ⟨hn, hl, hf⟩ := h
  obtain ⟨c, hc⟩ := (hS.image (fun x => -B x / A x)).exists_notMem
  have nz (s t : ℂ) (hst : s ≠ 0 ∨ t ≠ 0) :
      s ≠ 0 ∨ t + c * s ≠ 0 := by
    by_cases hs : s = 0
    · right
      rw [hs, mul_zero, add_zero]
      exact hst.resolve_left (fun hne => hne hs)
    · exact Or.inl hs
  refine ⟨c, ⟨fun x => nz (A x) (B x) (hn x), ?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨u, v, hu, hv, huv, he⟩ := hl x
    have hconst : AnalyticAt ℂ (fun _ : ℂ => c) (chartAt ℂ x x) :=
      analyticAt_const
    refine ⟨u, fun w => v w + c * u w, hu, hv.add (hconst.mul hu),
      nz _ _ huv, ?_⟩
    filter_upwards [he] with y hy
    change A y * (v (chartAt ℂ x y) + c * u (chartAt ℂ x y)) =
      (B y + c * A y) * u (chartAt ℂ x y)
    rw [mul_add, add_mul, hy]
    ring
  · intro a b hab
    have hab' : a + b * c ≠ 0 ∨ b ≠ 0 := by
      by_cases hb : b = 0
      · left
        rw [hb, zero_mul, add_zero]
        exact hab.resolve_right (fun hne => hne hb)
      · exact Or.inr hb
    apply (hf (a + b * c) b hab').subset
    intro x hx
    change a * A x + b * (B x + c * A x) = 0 at hx
    change (a + b * c) * A x + b * B x = 0
    calc
      _ = a * A x + b * (B x + c * A x) := by ring
      _ = 0 := hx
  · intro x hx hz
    by_cases ha : A x = 0
    · have hb := (hn x).resolve_left (fun hne => hne ha)
      rw [ha, mul_zero, add_zero] at hz
      exact hb hz
    · apply hc
      refine ⟨x, hx, ?_⟩
      change -B x / A x = c
      apply (div_eq_iff ha).mpr
      calc
        -B x = c * A x - (B x + c * A x) := by ring
        _ = c * A x := by rw [hz, sub_zero]

/-- Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32,
line 2851, uniqueness of marked curve isomorphisms. Given two independent
holomorphic differentials, choose a nonzero linear combination vanishing
at a point. Pairing it with the transported graph section gives a scalar
with a nonempty finite zero set of positive local orders, even if the
comparison has no fixed points. Choose the affine coordinate of the
associated pencil so that every scalar zero lies over a finite value. -/
theorem scalarAndPencilOfNonidentity
    [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    (hreg : RegularDiagonalCharts X) (a : X → X) (ha : Continuous a)
    (hol : ∀ x, a x = x → AnalyticAt ℂ
      ((chartAt ℂ x) ∘ a ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    (hgraph : ContinuousMap.Homotopic
      (⟨fun x => (x, a x), continuous_id.prodMk ha⟩ : C(X, X × X))
      (⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩ : C(X, X × X)))
    (hne : a ≠ id) {ω η : X → X → ℂ}
    (hω : IsHolomorphicDifferential ω) (hη : IsHolomorphicDifferential η)
    (hind : ∀ c d : ℂ, c ≠ 0 ∨ d ≠ 0 → ∃ x : X, c * ω x x + d * η x x ≠ 0) :
    ∃ f A B : X → ℂ, Continuous f ∧ IsFinitePencil A B ∧
      (∃ x : X, f x = 0) ∧ {x : X | f x = 0}.Finite ∧
      (∀ x : X, f x = 0 → B x ≠ 0) ∧
      ∀ x : X, f x = 0 →
        let e := chartAt ℂ x
        ∃ (m : ℕ) (u : ℂ → ℂ), 0 < m ∧ ContinuousAt u (e x) ∧ u (e x) ≠ 0 ∧
          ∀ᶠ w in 𝓝 (e x), f (e.symm w) = (w - e x) ^ m * u w := by
  obtain ⟨x₀, hx₀⟩ := hind 1 0 (Or.inl one_ne_zero)
  have hw : ω x₀ x₀ ≠ 0 := by
    simpa only [one_mul, zero_mul, add_zero] using hx₀
  let σ : X → X → ℂ := fun i x => η x₀ x₀ * ω i x + (-ω x₀ x₀) * η i x
  have hσ : IsHolomorphicDifferential σ :=
    differentialLinearCombination hω hη (η x₀ x₀) (-ω x₀ x₀)
  have nσ : ∃ y : X, σ y y ≠ 0 :=
    hind (η x₀ x₀) (-ω x₀ x₀) (Or.inr (neg_ne_zero.mpr hw))
  have zσ : σ x₀ x₀ = 0 := by
    dsimp only [σ]
    ring
  obtain ⟨f, cf, hz, horder⟩ :=
    scalarOfGraphAndDifferential hreg a ha hol hgraph hne σ hσ nσ
  have hfinσ := (differentialFiniteZeros hσ nσ).1
  have hfix := (finiteFixedPointsWithPositiveOrders a ha hol hne).1
  have hfin : {x : X | f x = 0}.Finite := by
    apply (hfinσ.union hfix).subset
    intro x hx
    exact (hz x).mp hx
  obtain ⟨A, B, hn, _, hl, hf⟩ := reducedDifferentialPencil hω hη hind
  have hp : IsFinitePencil A B := ⟨hn, hl, hf⟩
  obtain ⟨c, hp', hc⟩ := hp.movePoles hfin
  refine ⟨f, A, fun x => B x + c * A x, cf, hp',
    ⟨x₀, (hz x₀).mpr (Or.inl zσ)⟩, hfin, ?_, horder⟩
  exact fun x hx => hc x hx

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open Filter Topology
open scoped ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {A B : X → ℂ}

def FiberAt (A B : X → ℂ) (a : ℂ) : Set X := {x | A x = a * B x}

theorem IsFinitePencil.fiberFin (hp : IsFinitePencil A B) (a : ℂ) :
    (FiberAt A B a).Finite := by
  apply (hp.2.2 1 (-a) (Or.inl one_ne_zero)).subset
  intro x hx
  change 1 * A x + -a * B x = 0
  rw [one_mul, show A x = a * B x from hx, neg_mul, add_neg_cancel]

theorem IsFinitePencil.nonpole (hp : IsFinitePencil A B) {a : ℂ} {x : X}
    (hx : x ∈ FiberAt A B a) : B x ≠ 0 := by
  intro hz
  have e : A x = a * B x := hx
  rw [hz,mul_zero] at e
  exact (hp.1 x).elim (· e) (· hz)

theorem IsFinitePencil.affine (hp : IsFinitePencil A B) {a : ℂ} {x : X}
    (hx : x ∈ FiberAt A B a) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u (chartAt ℂ x x) ∧ u (chartAt ℂ x x) = a ∧
      ∀ᶠ y in 𝓝 x, A y = u (chartAt ℂ x y) * B y ∧ B y ≠ 0 := by
  let e := chartAt ℂ x
  obtain ⟨u,v,hu,hv,hn,he⟩ := hp.2.1 x
  have nv : v (e x) ≠ 0 := by
    intro hz
    have h : A x * v (e x) = B x * u (e x) := he.self_of_nhds
    rw [hz,mul_zero] at h
    exact (hn.resolve_right (fun t => t hz)) ((mul_eq_zero.mp h.symm).resolve_left (hp.nonpole hx))
  have hl : ∀ᶠ y in 𝓝 x, A y = (u / v) (e y) * B y ∧ B y ≠ 0 := by
    filter_upwards [he, (e.continuousAt (mem_chart_source ℂ x)).eventually
      (hv.continuousAt.eventually_ne nv)] with y hy hny
    have eq : A y = (u / v) (e y) * B y := by
      rw [Pi.div_apply,div_mul_eq_mul_div]
      exact (eq_div_iff hny).mpr (hy.trans (mul_comm _ _))
    refine ⟨eq, ?_⟩
    intro hz
    rw [hz,mul_zero] at eq
    exact (hp.1 y).elim (· eq) (· hz)
  exact ⟨_, hu.div hv nv, mul_right_cancel₀ (hp.nonpole hx)
    (hl.self_of_nhds.1.symm.trans hx), hl⟩


theorem factorPower {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hz : f z = 0) (hne : ¬ ∀ᶠ w in 𝓝 z, f w = 0) :
    ∃ (d : ℕ) (φ : ℂ → ℂ), 0 < d ∧ AnalyticAt ℂ φ z ∧ φ z = 0 ∧
      deriv φ z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, f w = φ w ^ d := by
  obtain ⟨d, u, hu, nu, hr⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
  have hd : 0 < d := by
    by_contra! ho
    have h := hr.self_of_nhds
    rw [hz,Nat.eq_zero_of_le_zero ho,pow_zero,one_smul] at h
    exact nu h.symm
  let b : ℂ → ℂ := fun w =>
    Complex.exp ((Complex.log (u w / u z) + Complex.log (u z)) / (d : ℂ))
  have hb : AnalyticAt ℂ b z := by
    have hs : u z / u z ∈ Complex.slitPlane := by rw [div_self nu]; exact Complex.one_mem_slitPlane
    exact (((hu.div_const.clog hs).add analyticAt_const).div_const).cexp
  let φ := fun w => (w - z) * b w
  have hφ : AnalyticAt ℂ φ z := (analyticAt_id.sub analyticAt_const).mul hb
  have hdφ : deriv φ z = b z := by
    have h := (((hasDerivAt_id' z).sub_const z).mul hb.differentiableAt.hasDerivAt).deriv
    change deriv ((fun x : ℂ => x - z) * b) z = b z
    simpa using h
  refine ⟨d,φ,hd,hφ,by simp [φ], hdφ.symm ▸ Complex.exp_ne_zero _, ?_⟩
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  filter_upwards [hr, hu.continuousAt.eventually_ne nu] with w hw hn
  rw [hw,smul_eq_mul,show φ w = (w - z) * b w from rfl, mul_pow]
  dsimp only [b]
  rw [← Complex.exp_nat_mul,mul_comm (d : ℂ),div_mul_cancel₀ _ hd',
    Complex.exp_add,Complex.exp_log (div_ne_zero hn nu), Complex.exp_log nu,div_mul_cancel₀ _ nu]


theorem IsFinitePencil.sheet (hp : IsFinitePencil A B) {a : ℂ} {x : X}
    (hx : x ∈ FiberAt A B a) :
    ∃ d : ℕ, ∃ L : OpenPartialHomeomorph X ℂ,
      0 < d ∧ x ∈ L.source ∧ L x = 0 ∧
      AnalyticAt ℂ ((chartAt ℂ x) ∘ L.symm) 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ FiberAt A B (a + L y ^ d) := by
  let e := chartAt ℂ x
  have hs : x ∈ e.source := mem_chart_source ℂ x
  have ht := e.map_source hs
  obtain ⟨u,hu,hu0,he⟩ := hp.affine hx
  let f := fun w => u w - a
  have hne : ¬ ∀ᶠ w in 𝓝 (e x), f w = 0 := by
    intro hc
    have hh : ∀ᶠ w in 𝓝 (e x), w ∈ e '' FiberAt A B a := by
      have hc' : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
        simpa only [e.left_inv hs] using (e.continuousAt_symm ht).tendsto
      filter_upwards [hc, hc'.eventually he, e.open_target.mem_nhds ht] with w hw hw' hw''
      refine ⟨e.symm w, ?_, e.right_inv hw''⟩
      change A (e.symm w) = a * B (e.symm w)
      rw [hw'.1, show chartAt ℂ x (e.symm w) = w from e.right_inv hw'', sub_eq_zero.mp hw]
    let U := e '' FiberAt A B a \ {e x}
    have hu : Uᶜ ∈ 𝓝 (e x) :=
      (((hp.fiberFin a).image e).diff.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl))
    have h' : ∀ᶠ w in 𝓝[≠] (e x), w ∈ e '' FiberAt A B a ∧ w ∈ Uᶜ :=
      (hh.and (show ∀ᶠ w in 𝓝 (e x), w ∈ Uᶜ from hu)).filter_mono nhdsWithin_le_nhds
    obtain ⟨w, ⟨hw,hm⟩, hne'⟩ := (h'.and (show ∀ᶠ w in 𝓝[≠] e x, w ≠ e x from self_mem_nhdsWithin)).exists
    exact hm ⟨hw,hne'⟩
  obtain ⟨d,φ,hd,hφ,hφ0,nd,hpow⟩ := factorPower
    (show AnalyticAt ℂ f (e x) from hu.sub analyticAt_const)
    (sub_eq_zero.mpr hu0) hne
  have hdφ := hφ.hasStrictDerivAt.hasStrictFDerivAt_equiv nd
  let g := hdφ.toOpenPartialHomeomorph φ
  have hg : e x ∈ g.source := hdφ.mem_toOpenPartialHomeomorph_source
  let L := e.trans g
  have gl : g (e x) = 0 := hφ0
  have gt : 0 ∈ g.target := gl ▸ g.map_source hg
  have inv : g.symm 0 = e x := gl ▸ g.left_inv hg
  refine ⟨d,L,hd,⟨hs,hg⟩,gl,?_,?_⟩
  · have hg' : AnalyticAt ℂ g.symm 0 := by
      apply g.analyticAt_symm (i := ContinuousLinearEquiv.unitsEquivAut ℂ
        (Units.mk0 _ nd)) gt
      · rw [inv]; exact hφ
      · rw [inv]; exact hdφ.hasFDerivAt.fderiv
    apply hg'.congr
    have hn : g.symm 0 ∈ e.target := inv.symm ▸ ht
    filter_upwards [(g.continuousAt_symm gt).eventually (e.open_target.mem_nhds hn)] with t ht'
    exact (e.right_inv ht').symm
  · filter_upwards [he, (e.continuousAt hs).eventually hpow] with y hy hy'
    change u (e y) - a = L y ^ d at hy'
    change A y = (a + L y ^ d) * B y
    rw [hy.1, ← hy',add_sub_cancel]


theorem IsFinitePencil.away (hp : IsFinitePencil A B) {a : ℂ} {x : X}
    (hx : x ∉ FiberAt A B a) {Q : ℂ → ℂ} (cq : ContinuousAt Q 0) (q0 : Q 0 = a) :
    ∀ᶠ z : ℂ × X in 𝓝 (0,x), z.2 ∉ FiberAt A B (Q z.1) := by
  let e := chartAt ℂ x
  obtain ⟨u,v,hu,hv,hn,he⟩ := hp.2.1 x
  have hne : u (e x) - Q 0 * v (e x) ≠ 0 := by
    rw [q0,sub_ne_zero]
    intro hc
    have nv : v (e x) ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hc
      exact (hn.resolve_right (fun t => t hz)) hc
    apply hx
    change A x = a * B x
    apply mul_right_cancel₀ nv
    rw [he.self_of_nhds,show u (chartAt ℂ x x) = _ from hc]
    ring
  have ce : ContinuousAt (fun z : ℂ × X => e z.2) (0,x) :=
    (e.continuousAt (mem_chart_source ℂ x)).comp continuous_snd.continuousAt
  have cu : ContinuousAt (fun z : ℂ × X => u (e z.2)) (0,x) := hu.continuousAt.tendsto.comp ce.tendsto
  have cv : ContinuousAt (fun z : ℂ × X => v (e z.2)) (0,x) := hv.continuousAt.tendsto.comp ce.tendsto
  have cq' : ContinuousAt (fun z : ℂ × X => Q z.1) (0,x) := cq.tendsto.comp (continuous_fst.tendsto ((0:ℂ),x))
  have cf := cu.sub (cq'.mul cv)
  filter_upwards [cf.eventually_ne hne,continuous_snd.continuousAt.eventually he] with z hz ht
  intro hy
  apply hz
  apply sub_eq_zero.mpr
  have eq : A z.2 = Q z.1 * B z.2 := hy
  have nb := hp.nonpole hy
  apply mul_left_cancel₀ nb
  change B z.2 * u (e z.2) = B z.2 * (Q z.1 * v (e z.2))
  rw [← ht,eq]; ring

theorem finRoots {d : ℕ} (hd : 0 < d) :
    {z : ℂ | z ^ d = 1}.Finite := by
  apply (Polynomial.finite_setOf_isRoot (Polynomial.X_pow_sub_C_ne_zero hd (1:ℂ))).subset
  intro z hz
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero]
  exact hz

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end

open Filter Topology
open scoped ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {A B : X → ℂ}

def plainProduct (hp : IsFinitePencil A B) (f : X → ℂ) (a : ℂ) : ℂ :=
  ∏ x ∈ (hp.fiberFin a).toFinset, f x

theorem IsFinitePencil.sheets [CompactSpace X] [T2Space X] (hp : IsFinitePencil A B)
    (f : X → ℂ) (a : ℂ) :
    ∃ (n : ℕ) (s : Finset (X × ℂ)) (Y : X × ℂ → ℂ → X),
      0 < n ∧ (∀ i ∈ s, ∀ᶠ t in 𝓝 (0 : ℂ), ContinuousAt (Y i) t) ∧
      (∀ i ∈ s, AnalyticAt ℂ ((chartAt ℂ (Y i 0)) ∘ Y i) 0) ∧
      (∀ i ∈ s, ∀ᶠ t in 𝓝 (0 : ℂ), Y i t ∈ FiberAt A B (a + t ^ n)) ∧
      (∀ x ∈ FiberAt A B a, ∃ i ∈ s, Y i 0 = x) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), plainProduct hp f (a + t ^ n) = ∏ i ∈ s, f (Y i t) := by
  classical
  let F := (hp.fiberFin a).toFinset
  have hF (x : X) : x ∈ F ↔ x ∈ FiberAt A B a := Set.Finite.mem_toFinset _
  have hall (x : X) : ∃ d : ℕ, ∃ L : OpenPartialHomeomorph X ℂ, 0 < d ∧
      (x ∈ F → x ∈ L.source ∧ L x = 0 ∧ AnalyticAt ℂ ((chartAt ℂ x) ∘ L.symm) 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ FiberAt A B (a + L y ^ d)) := by
    by_cases hx : x ∈ F
    · obtain ⟨d,L,hd,h⟩ := hp.sheet ((hF x).mp hx)
      exact ⟨d,L,hd,fun _ => h⟩
    · exact ⟨1,chartAt ℂ x,one_pos,fun h => absurd h hx⟩
  choose d L hd hs using hall
  let n := ∏ x ∈ F, d x
  have hn : 0 < n := Finset.prod_pos fun x _ => hd x
  let m := fun x => n / d x
  have hmd (x : X) (hx : x ∈ F) : m x * d x = n :=
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem d hx)
  have hm (x : X) (hx : x ∈ F) : 0 < m x := by
    by_contra! h
    have h' := hmd x hx
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at h'
    exact hn.ne h'
  let S := {i : X × ℂ | i.1 ∈ F ∧ i.2 ^ d i.1 = 1}
  have hS : S.Finite := by
    apply (F.finite_toSet.biUnion (fun x _ => (finRoots (hd x)).image (Prod.mk x))).subset
    intro i hi
    exact Set.mem_iUnion.mpr ⟨i.1,Set.mem_iUnion.mpr ⟨hi.1,i.2,hi.2,rfl⟩⟩
  let s := hS.toFinset
  have mem (i : X × ℂ) : i ∈ s ↔ i.1 ∈ F ∧ i.2 ^ d i.1 = 1 := Set.Finite.mem_toFinset _
  let R := fun (i : X × ℂ) (t : ℂ) => i.2 * t ^ m i.1
  let Y := fun (i : X × ℂ) => (L i.1).symm ∘ R i
  have hR (i : X × ℂ) (hi : i ∈ s) : R i 0 = 0 := by
    dsimp only [R]; rw [zero_pow (hm i.1 ((mem i).mp hi).1).ne',mul_zero]
  have hY (i : X × ℂ) (hi : i ∈ s) : Y i 0 = i.1 := by
    obtain ⟨h,k,_⟩ := hs i.1 ((mem i).mp hi).1
    change (L i.1).symm (R i 0) = i.1
    rw [hR i hi, ← k, (L i.1).left_inv h]
  have hR' (i : X × ℂ) : AnalyticAt ℂ (R i) 0 :=
    analyticAt_const.mul (analyticAt_id.fun_pow _)
  have good (i : X × ℂ) (hi : i ∈ s) : ∀ᶠ t in 𝓝 0,
      R i t ∈ (L i.1).target := by
    obtain ⟨h,k,_⟩ := hs i.1 ((mem i).mp hi).1
    apply (hR' i).continuousAt.eventually
    apply (L i.1).open_target.mem_nhds
    rw [hR i hi, ← k]
    exact (L i.1).map_source h

  have cY (i : X × ℂ) (hi : i ∈ s) :
      ∀ᶠ t in 𝓝 0, ContinuousAt (Y i) t := by
    filter_upwards [good i hi, (hR' i).eventually_analyticAt] with t ht hc
    exact ((L i.1).continuousAt_symm ht).comp hc.continuousAt
  have LY (i : X × ℂ) (hi : i ∈ s) :
      ∀ᶠ t in 𝓝 0, L i.1 (Y i t) = R i t :=
    (good i hi).mono fun _ ht => (L i.1).right_inv ht
  have pY (i : X × ℂ) (hi : i ∈ s) :
      ∀ᶠ t in 𝓝 0, Y i t ∈ FiberAt A B (a + t ^ n) := by
    obtain ⟨hx,hζ⟩ := (mem i).mp hi
    have tend : Tendsto (Y i) (𝓝 0) (𝓝 i.1) :=
      hY i hi ▸ (cY i hi).self_of_nhds.tendsto
    filter_upwards [LY i hi, tend.eventually (hs i.1 hx).2.2.2] with t ht hz
    rw [ht,show R i t = i.2 * t ^ m i.1 from rfl,mul_pow,hζ,one_mul,← pow_mul,hmd i.1 hx] at hz
    exact hz
  refine ⟨n,s,Y,hn,cY,?_,pY,?_,?_⟩
  · intro i hi
    rw [hY i hi]
    have hh := (hs i.1 ((mem i).mp hi).1).2.2.1
    rw [← hR i hi] at hh
    exact hh.comp (hR' i)
  · intro x hx
    have hh : (x,1) ∈ s := (mem _).mpr ⟨(hF x).mpr hx, one_pow _⟩
    exact ⟨(x,1),hh,hY _ hh⟩
  · let Q := fun t : ℂ => a + t ^ n
    have q0 : Q 0 = a := by simp [Q,hn.ne']
    have cq : ContinuousAt Q 0 := continuousAt_const.add (continuousAt_id.pow _)
    have surj : ∀ᶠ t : ℂ in 𝓝 0, ∀ y : X, y ∈ Set.univ →
        t ≠ 0 → y ∈ FiberAt A B (Q t) → ∃ i ∈ s, Y i t = y := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      by_cases hx : x ∈ F
      · obtain ⟨hl,_,_,hb⟩ := hs x hx
        have cs : ContinuousAt (Prod.snd : ℂ × X → X) (0,x) := continuous_snd.continuousAt
        filter_upwards [cs.eventually hb, cs.eventually ((L x).open_source.mem_nhds hl)] with z hz hs'
        intro ht hy
        let ζ := L x z.2 / z.1 ^ m x
        have he : L x z.2 ^ d x = z.1 ^ n := by
          apply add_left_cancel (a := a)
          apply mul_right_cancel₀ (hp.nonpole hy)
          exact (show A z.2 = _ from hz).symm.trans hy
        have hzeta : ζ ^ d x = 1 := by
          dsimp only [ζ]
          rw [div_pow, ← pow_mul, hmd x hx, he, div_self (pow_ne_zero _ ht)]
        refine ⟨(x,ζ),(mem _).mpr ⟨hx,hzeta⟩,?_⟩
        change (L x).symm (L x z.2 / z.1 ^ m x * z.1 ^ m x) = z.2
        rw [div_mul_cancel₀ _ (pow_ne_zero _ ht), (L x).left_inv hs']
      · filter_upwards [hp.away (mt (hF x).mpr hx) cq q0] with z hz
        exact fun _ h => absurd h hz
    have inj (i : X × ℂ) (hi : i ∈ s) (j : X × ℂ) (hj : j ∈ s) :
        ∀ᶠ t in 𝓝 0, t ≠ 0 → Y i t = Y j t → i = j := by
      by_cases he : i.1 = j.1
      · filter_upwards [LY i hi, LY j hj] with t ht ht'
        intro h h'
        rw [he,h',ht'] at ht
        dsimp only [R] at ht
        rw [he] at ht
        exact Prod.ext he (mul_right_cancel₀ (pow_ne_zero _ h) ht.symm)
      · have h₀ : Y i 0 ≠ Y j 0 := by rw [hY i hi,hY j hj]; exact he
        obtain ⟨U,V,hu,hv,hui,hvj,hdis⟩ := t2_separation h₀
        filter_upwards [(cY i hi).self_of_nhds (hu.mem_nhds hui),
          (cY j hj).self_of_nhds (hv.mem_nhds hvj)] with t ht ht'
        intro _ he
        exact (Set.disjoint_left.mp hdis ht (he.symm ▸ ht')).elim
    have hI := (eventually_all_finset s).mpr fun i hi =>
      (eventually_all_finset s).mpr (inj i hi)
    have hP := (eventually_all_finset s).mpr pY
    filter_upwards [surj.filter_mono nhdsWithin_le_nhds, hI.filter_mono nhdsWithin_le_nhds,
      hP.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hi hp' ht0
    symm
    apply Finset.prod_bij (fun i _ => Y i t)
    · intro i hi
      exact (Set.Finite.mem_toFinset _).mpr (hp' i hi)
    · exact fun i ii j jj => hi i ii j jj ht0
    · intro y hy
      obtain ⟨i,hii,heq⟩ := ht y (Set.mem_univ _) ht0 ((Set.Finite.mem_toFinset _).mp hy)
      exact ⟨i,hii,heq⟩
    · intros; rfl

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end

open Filter Topology
open scoped ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {A B : X → ℂ}


theorem branchLimit {g H : ℂ → ℂ} {a : ℂ} {n : ℕ} (hn : 0 < n)
    (hh : ∀ᶠ t in 𝓝 0, ContinuousAt H t)
    (hg : ∀ᶠ t in 𝓝[≠] (0:ℂ), g (a + t ^ n) = H t) :
    (∀ᶠ t : ℂ in 𝓝 0, limUnder (𝓝[≠] (a+t^n)) g = H t) ∧
    ∀ᶠ z : ℂ in 𝓝[≠] a, limUnder (𝓝[≠] z) g = g z := by
  let Q := fun t : ℂ => a + t ^ n
  have q0 : Q 0 = a := by simp [Q,hn.ne']
  have mapQ (t : ℂ) : map Q (𝓝 t) = 𝓝 (Q t) := by
    letI : NeZero n := ⟨hn.ne'⟩
    exact ((isOpenMap_add_left a).comp (Complex.isOpenQuotientMap_pow n).isOpenMap).map_nhds_eq
      (continuousAt_const.add (continuousAt_id.pow _))
  have map0 : map Q (𝓝 0) = 𝓝 a := (mapQ 0).trans (congrArg nhds q0)
  have ha : Tendsto g (𝓝[≠] a) (𝓝 (H 0)) := by
    intro U hU
    change ∀ᶠ z in 𝓝[≠] a, g z ∈ U
    rw [eventually_nhdsWithin_iff,← map0,eventually_map]
    have he := eventually_nhdsWithin_iff.mp hg
    filter_upwards [he,hh.self_of_nhds.tendsto.eventually hU] with t ht hu hne
    have ht0 : t ≠ 0 := fun e => hne (e.symm ▸ q0)
    change g (a + t ^ n) ∈ U
    rw [ht ht0]
    exact hu
  have hc : ∀ᶠ t in 𝓝 0, t ≠ 0 → ContinuousAt g (Q t) ∧ g (Q t) = H t := by
    have he := eventually_nhdsWithin_iff.mp hg
    filter_upwards [hh,he.eventually_nhds] with t ht ht' hne
    have e : H =ᶠ[𝓝 t] g ∘ Q := by
      filter_upwards [ht',eventually_ne_nhds hne] with v hv hv'
      exact (hv hv').symm
    have hcont := ht.congr e
    exact ⟨by
      change Tendsto g (𝓝 (Q t)) (𝓝 (g (Q t)))
      rw [← mapQ,tendsto_map'_iff]
      exact hcont,e.eq_of_nhds.symm⟩
  constructor
  · filter_upwards [hc] with t ht
    by_cases h : t = 0
    · subst t
      change limUnder (𝓝[≠] Q 0) g = H 0
      rw [q0,ha.limUnder_eq]
    · exact ((ht h).1.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq.trans (ht h).2
  · rw [eventually_nhdsWithin_iff, ← map0, eventually_map]
    filter_upwards [hc] with t ht hne
    have ht0 : t ≠ 0 := fun e => hne (e.symm ▸ q0)
    exact ((ht ht0).1.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq


def normPencil (hp : IsFinitePencil A B) (f : X → ℂ) (a : ℂ) : ℂ :=
  limUnder (𝓝[≠] a) (plainProduct hp f)

def PositiveOrders (f : X → ℂ) : Prop :=
  ∀ x : X, f x = 0 →
    let e := chartAt ℂ x
    ∃ (m : ℕ) (u : ℂ → ℂ), 0 < m ∧ ContinuousAt u (e x) ∧ u (e x) ≠ 0 ∧
      ∀ᶠ w in 𝓝 (e x), f (e.symm w) = (w - e x) ^ m * u w

theorem IsFinitePencil.normAt [CompactSpace X] [T2Space X] (hp : IsFinitePencil A B)
    {f : X → ℂ} (cf : Continuous f) (hf : PositiveOrders f) (a : ℂ) :
    ContinuousAt (normPencil hp f) a ∧
    (normPencil hp f a ≠ 0 ↔ ∀ x ∈ FiberAt A B a, f x ≠ 0) ∧
    Tendsto (plainProduct hp f) (𝓝[≠] a) (𝓝 (normPencil hp f a)) ∧
    (normPencil hp f a = 0 → ∃ (n m : ℕ) (b : ℂ → ℂ),
      0 < n ∧ 0 < m ∧ ContinuousAt b 0 ∧ b 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), normPencil hp f (a + t ^ n) = t ^ m * b t) := by
  obtain ⟨n,s,Y,hn,cy,hy,py,hcover,prod⟩ := hp.sheets f a
  have ch : ∀ᶠ t in 𝓝 (0 : ℂ), ContinuousAt (fun t => ∏ i ∈ s, f (Y i t)) t := by
    filter_upwards [(eventually_all_finset s).mpr cy] with t ht
    exact tendsto_finsetProd _ fun i hi => (cf.continuousAt.comp (ht i hi)).tendsto
  obtain ⟨he,hg⟩ := branchLimit hn ch prod
  have hp' (i : X × ℂ) (hi : i ∈ s) : ∀ᶠ t in 𝓝 0, A (Y i t) / B (Y i t) = a + t ^ n := by
    filter_upwards [py i hi] with t ht
    exact (div_eq_iff (hp.nonpole ht)).mpr ht
  obtain ⟨cc,hz,ho⟩ := finiteBranchProductAt f cf hf (fun y => A y / B y)
    (normPencil hp f) a hn s Y (fun i hi => (cy i hi).self_of_nhds) hy hp' he
  refine ⟨cc,hz.trans ?_,?_,?_⟩
  · constructor
    · intro hall x hx
      obtain ⟨i,hi,rfl⟩ := hcover x hx
      exact hall i hi
    · intro hall i hi
      have h := (py i hi).self_of_nhds
      rw [zero_pow hn.ne',add_zero] at h
      exact hall _ h
  · exact (cc.tendsto.mono_left nhdsWithin_le_nhds).congr' hg
  · intro h0
    obtain ⟨m,b,hm,hb⟩ := ho h0
    exact ⟨n,m,b,hn,hm,hb⟩

theorem IsFinitePencil.flip (hp : IsFinitePencil A B) : IsFinitePencil B A := by
  refine ⟨fun x => (hp.1 x).symm, ?_, ?_⟩
  · intro x
    obtain ⟨u,v,hu,hv,hne,he⟩ := hp.2.1 x
    exact ⟨v,u,hv,hu,hne.symm,he.mono fun _ h => h.symm⟩
  · intro c d h
    simpa only [add_comm] using hp.2.2 d c h.symm

theorem IsFinitePencil.normInv [CompactSpace X] [T2Space X] (hp : IsFinitePencil A B)
    {f : X → ℂ} (cf : Continuous f) (hf : PositiveOrders f) {a : ℂ} (ha : a ≠ 0) :
    normPencil hp f a = normPencil hp.flip f a⁻¹ := by
  have hi : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] a) (𝓝[≠] a⁻¹) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_inv₀ ha).tendsto.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ z in 𝓝[≠] a, z ≠ a from self_mem_nhdsWithin).mono fun _ h => inv_injective.ne h⟩
  apply Tendsto.limUnder_eq
  apply (((hp.flip.normAt cf hf a⁻¹).2.2.1).comp hi).congr'
  filter_upwards [(eventually_ne_nhds ha).filter_mono nhdsWithin_le_nhds] with z hz
  change plainProduct hp.flip f z⁻¹ = plainProduct hp f z
  unfold plainProduct
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext y
  rw [Set.Finite.mem_toFinset,Set.Finite.mem_toFinset]
  change B y = z⁻¹ * A y ↔ A y = z * B y
  constructor
  · intro h; rw [h,mul_inv_cancel_left₀ hz]
  · intro h; rw [h,inv_mul_cancel_left₀ hz]


/-- A scalar on a closed Riemann surface cannot have strictly positive
local orders at all its zeros unless it is nowhere zero. We take the norm
to the projective line, counting branch multiplicities by limits. -/
theorem IsFinitePencil.noPositiveZeros [CompactSpace X] [T2Space X] (hp : IsFinitePencil A B)
    {f : X → ℂ} (cf : Continuous f) (hf : PositiveOrders f)
    (hn : ∀ x, f x = 0 → B x ≠ 0) : ∀ x, f x ≠ 0 := by
  have h := hp.normAt cf hf
  have hi := hp.flip.normAt cf hf 0
  let c := normPencil hp.flip f 0
  have nc : c ≠ 0 := by
    apply hi.2.1.mpr
    intro x hx hz
    exact (hn x hz) ((show B x = 0 * A x from hx).trans (zero_mul _))
  have hs : ∀ᶠ z : ℂ in 𝓝 0, normPencil hp.flip f z ≠ 0 ∧
      normPencil hp.flip f z / c ∈ Complex.slitPlane := by
    refine (hi.1.eventually_ne nc).and ?_
    apply (hi.1.div_const c).eventually
    apply Complex.isOpen_slitPlane.mem_nhds
    change c / c ∈ Complex.slitPlane
    rw [div_self nc]
    exact Complex.one_mem_slitPlane
  obtain ⟨δ,hδ,hU⟩ := Metric.mem_nhds_iff.mp hs
  have hinfty : ∃ (R : ℝ) (c : ℂ), c ≠ 0 ∧ ∀ w : ℂ, R ≤ ‖w‖ →
      normPencil hp f w ≠ 0 ∧ normPencil hp f w / c ∈ Complex.slitPlane := by
    refine ⟨δ⁻¹ + 1,c,nc,?_⟩
    intro w hw
    have ht : δ⁻¹ < ‖w‖ := lt_of_lt_of_le (lt_add_one _) hw
    have nw : w ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hδ).trans ht)
    rw [hp.normInv cf hf nw]
    apply hU
    rw [Metric.mem_ball,dist_zero_right,norm_inv]
    exact (inv_lt_comm₀ (norm_pos_iff.mpr nw) hδ).mpr ht
  have hg := noPositiveZerosAfterPowerSubstitution _ (continuous_iff_continuousAt.mpr
    fun a => (h a).1) hinfty (fun a => (h a).2.2.2)
  intro x hx
  have hn' := hn x hx
  exact ((h (A x / B x)).2.1.mp (hg _) x (div_mul_cancel₀ _ hn').symm) hx

/-- Geometric genus at least two, using the analytic definition
g = dim H⁰(X, Ω¹). Linear independence is tested on values in charts
centred at each point, so off-chart values play no role. -/
def GeometricGenusAtLeastTwo (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : Prop :=
  ∃ ω η : X → X → ℂ, IsHolomorphicDifferential ω ∧ IsHolomorphicDifferential η ∧
    ∀ c d : ℂ, c ≠ 0 ∨ d ≠ 0 → ∃ x : X, c * ω x x + d * η x x ≠ 0

theorem homotopicGraphRigid [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    (hreg : RegularDiagonalCharts X) (hg : GeometricGenusAtLeastTwo X)
    (a : X → X) (ha : Continuous a)
    (hol : ∀ x, a x = x → AnalyticAt ℂ
      ((chartAt ℂ x) ∘ a ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    (hgraph : ContinuousMap.Homotopic
      (⟨fun x => (x, a x), continuous_id.prodMk ha⟩ : C(X, X × X))
      (⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩ : C(X, X × X))) : a = id := by
  by_contra hne
  obtain ⟨ω,η,hω,hη,hind⟩ := hg
  obtain ⟨f,A,B,cf,hp,⟨x,hx⟩,_,hn,hf⟩ :=
    scalarAndPencilOfNonidentity hreg a ha hol hgraph hne hω hη hind
  exact hp.noPositiveZeros cf hf hn x hx


/-- The ordinary holomorphic change-of-chart condition for a Riemann surface. -/
def ComplexAtlas (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : Prop :=
  ∀ i j x : X, x ∈ (chartAt ℂ i).source → x ∈ (chartAt ℂ j).source →
    AnalyticAt ℂ ((chartAt ℂ j) ∘ (chartAt ℂ i).symm) (chartAt ℂ i x)

def HolomorphicMap {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    (h : X → Z) : Prop :=
  ∀ x : X, AnalyticAt ℂ ((chartAt ℂ (h x)) ∘ h ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

/-- Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32, line 2851.
A marked biholomorphism of curves of geometric genus at least two is unique.
It suffices that the markings are homeomorphisms and that the two marking
conditions hold through ordinary homotopies: smooth orientation preserving
isotopies in particular give such homotopies by forgetting regularity.
Only holomorphy of the first map and the inverse of the second is needed. -/
theorem markedCurveIsomorphismRigidity
    {S Z : Type*} [TopologicalSpace S] [TopologicalSpace Z] [ChartedSpace ℂ Z]
    [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hx : ComplexAtlas X) (hg : GeometricGenusAtLeastTwo X)
    (m : S ≃ₜ X) (n : S ≃ₜ Z) (h k : X ≃ₜ Z)
    (hh : HolomorphicMap h) (hk : HolomorphicMap k.symm)
    (ih : ContinuousMap.Homotopic
      (⟨fun s => h (m s), h.continuous.comp m.continuous⟩ : C(S,Z))
      (⟨n,n.continuous⟩ : C(S,Z)))
    (ik : ContinuousMap.Homotopic
      (⟨fun s => k (m s), k.continuous.comp m.continuous⟩ : C(S,Z))
      (⟨n,n.continuous⟩ : C(S,Z))) : h = k := by
  have hr : RegularDiagonalCharts X := by
    intro i j x hi hj
    have ho := hx i j x hi hj
    exact ⟨ho.hasStrictDerivAt,ho.deriv.continuousAt⟩
  let a : X → X := k.symm ∘ h
  have ha : Continuous a := k.symm.continuous.comp h.continuous
  have hol : ∀ x, a x = x → AnalyticAt ℂ
      ((chartAt ℂ x) ∘ a ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    intro x hax
    let e := chartAt ℂ x
    let v := chartAt ℂ (h x)
    have he : x ∈ e.source := mem_chart_source ℂ x
    have hv : h x ∈ v.source := mem_chart_source ℂ (h x)
    have hh' := hh x
    have hk' := hk (h x)
    rw [show k.symm (h x) = x from hax] at hk'
    have h0 : (v ∘ h ∘ e.symm) (e x) = v (h x) := by simp only [Function.comp_apply, e.left_inv he]
    have hkv : AnalyticAt ℂ (e ∘ k.symm ∘ v.symm) ((v ∘ h ∘ e.symm) (e x)) := by
      rw [h0]; exact hk'
    apply (hkv.comp hh').congr
    have tend : Tendsto (h ∘ e.symm) (𝓝 (e x)) (𝓝 (h x)) := by
      simpa only [Function.comp_apply,e.left_inv he] using
        (h.continuous.continuousAt.comp (e.continuousAt_symm (e.map_source he))).tendsto
    filter_upwards [tend.eventually (v.open_source.mem_nhds hv)] with z hz
    change e (k.symm (v.symm (v (h (e.symm z))))) = e (k.symm (h (e.symm z)))
    change h (e.symm z) ∈ v.source at hz
    rw [v.left_inv hz]
  have hgraph := comparisonGraphHomotopicDiagonal m ⟨n,n.continuous⟩ h k ih ik
  have he := homotopicGraphRigid hr hg a ha hol hgraph
  ext x
  have hx' : k.symm (h x) = x := congrFun he x
  exact k.symm.injective (hx'.trans (k.symm_apply_apply x).symm)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
