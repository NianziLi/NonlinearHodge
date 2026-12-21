import NonlinearBKNMorphism.Analysis.HarmonicMaps.DisplacementCompactnessModuloCentralizer
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The symmetric-space geometry used in the proof of Theorem 5.16 of
G-harmonic metrics and Higgs bundles. We use the Cartan distance and
tangent quotient of the bounded-displacement theorem. The centered
exponential coordinates below are constructed on the actual coset space. -/

noncomputable section
open Filter Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups.Ray

namespace ComplexFiberBundle.Analysis.HarmonicMaps.ImageBounds
open ComplexFiberBundle.Analysis.HarmonicMaps.Cartan

variable {G E V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The compact real form and the invariant symmetric-space distance,
with the radial convention of displacementCompactnessModuloCentralizer. -/
structure CartanMetric (c : ExpChart G E) (K : Subgroup G)
    (h : TangentMetric c K V) where
  compactK : IsCompact (K : Set G)
  span : Spans c K
  direct : Direct c K
  d : G ⧸ K → G ⧸ K → ℝ
  symmetric : ∀ a b, d a b = d b a
  triangle : ∀ a b u, d a u ≤ d a b + d b u
  invariant : ∀ (g : G) (a b : G ⧸ K), d (g • a) (g • b) = d a b
  radial : ∀ X ∈ pSpace c K,
    d (QuotientGroup.mk (1 : G)) (QuotientGroup.mk (c.exp X)) = ‖h.q X‖

namespace CartanMetric

variable {c : ExpChart G E} {K : Subgroup G} {h : TangentMetric c K V}
    (m : CartanMetric c K h)

theorem act_mk (a b : G) :
    a • (QuotientGroup.mk b : G ⧸ K) = QuotientGroup.mk (a*b) := rfl

theorem act_origin (a : G) :
    a • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk a := by
  rw [act_mk, mul_one]

theorem move (a b : G) :
    m.d (QuotientGroup.mk a) (QuotientGroup.mk b) =
      m.d (QuotientGroup.mk (1 : G)) (QuotientGroup.mk (a⁻¹*b)) := by
  have e := m.invariant a (QuotientGroup.mk (1 : G)) (QuotientGroup.mk (a⁻¹*b))
  rw [act_mk, act_mk, mul_one, ← mul_assoc, mul_inv_cancel, one_mul] at e
  exact e

theorem zero_origin :
    m.d (QuotientGroup.mk (1 : G)) (QuotientGroup.mk (1 : G)) = 0 := by
  have e := m.radial 0 (pZero h)
  rw [c.exp_zero, map_zero, norm_zero] at e
  exact e

theorem diag (y : G ⧸ K) : m.d y y = 0 := by
  obtain ⟨a,rfl⟩ : ∃ a : G, QuotientGroup.mk a = y := Quotient.exists_rep y
  rw [m.move, inv_mul_cancel, m.zero_origin]

/-- Displacement of the origin, used to access the proved Cartan
properness and polar decomposition results. -/
def gauge : Gauge c K h where
  compactK := m.compactK
  span := m.span
  direct := m.direct
  F := fun g => m.d (QuotientGroup.mk (1 : G)) (QuotientGroup.mk g)
  nonneg := by
    intro g
    have e := m.triangle (QuotientGroup.mk (1 : G)) (QuotientGroup.mk g)
      (QuotientGroup.mk (1 : G))
    rw [m.zero_origin, m.symmetric (QuotientGroup.mk g) (QuotientGroup.mk (1 : G))] at e
    linarith
  inv := by
    intro g
    have e := m.move g 1
    rw [mul_one] at e
    exact e.symm.trans (m.symmetric _ _)
  subadd := by
    intro a b
    have e := m.triangle (QuotientGroup.mk (1 : G)) (QuotientGroup.mk a)
      (QuotientGroup.mk (a*b))
    rw [m.move a (a*b), inv_mul_cancel_left] at e
    exact e
  vanish := by
    intro k hk
    have e : (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk k :=
      QuotientGroup.eq.mpr (by simpa using hk)
    exact (congrArg (m.d (QuotientGroup.mk (1 : G))) e.symm).trans m.zero_origin
  radial := m.radial

theorem radiusContinuous : Continuous (m.d (QuotientGroup.mk (1 : G))) := by
  refine continuous_def.mpr ?_
  intro s hs
  change IsOpen (m.gauge.F ⁻¹' s)
  exact hs.preimage m.gauge.continuous

theorem compactRadius (r : ℝ) :
    IsCompact {y | m.d (QuotientGroup.mk (1 : G)) y ≤ r} := by
  let p : G → G ⧸ K := QuotientGroup.mk
  have e : {y | m.d (QuotientGroup.mk (1 : G)) y ≤ r} =
      p '' {g : G | m.gauge.F g ≤ r} := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,ha⟩ : ∃ a : G, p a = y := Quotient.exists_rep y
      refine ⟨a,?_,ha⟩
      change m.d (QuotientGroup.mk (1 : G)) (p a) ≤ r
      rw [ha]
      exact hy
    · rintro ⟨a,ha,rfl⟩
      exact ha
  rw [e]
  exact (m.gauge.compactSublevel r).image
    (show Continuous p from continuous_quotient_mk')

/-- The inverse of the tangent quotient restricted to the Cartan summand. -/
def sectionL : V →L[ℝ] E := m.gauge.sectionMap.choose

theorem section_mem (v : V) : m.sectionL v ∈ pSpace c K :=
  m.gauge.sectionMap.choose_spec.1 v

theorem q_section (v : V) : h.q (m.sectionL v) = v :=
  m.gauge.sectionMap.choose_spec.2.1 v

theorem section_q (X : E) (hX : X ∈ pSpace c K) : m.sectionL (h.q X) = X :=
  m.gauge.sectionMap.choose_spec.2.2 X hX

def shift (v : V) : G := c.exp (m.sectionL v)

def point (v : V) : G ⧸ K := QuotientGroup.mk (m.shift v)

theorem point_norm (v : V) :
    m.d (QuotientGroup.mk (1 : G)) (m.point v) = ‖v‖ := by
  change m.d (QuotientGroup.mk (1 : G)) (QuotientGroup.mk (c.exp (m.sectionL v))) = _
  rw [m.radial _ (m.section_mem v), m.q_section]

theorem point_add (v : V) (s t : ℝ) :
    m.shift (s • v) • m.point (t • v) = m.point ((s+t) • v) := by
  change (QuotientGroup.mk (c.exp (m.sectionL (s • v)) *
    c.exp (m.sectionL (t • v))) : G ⧸ K) =
    QuotientGroup.mk (c.exp (m.sectionL ((s+t) • v)))
  simp only [map_smul, c.exp_add]

theorem point_double (v : V) :
    m.point ((2 : ℝ) • v) = m.shift v • m.point v := by
  simpa only [one_smul, one_add_one_eq_two] using (m.point_add v 1 1).symm

theorem step_distance (u v : V) :
    m.d (m.point u) (m.shift u • m.point v) = ‖v‖ := by
  have e := m.invariant (m.shift u) (QuotientGroup.mk (1 : G)) (m.point v)
  rw [act_origin, m.point_norm] at e
  exact e

/-- The exponential rays are constant-speed geodesics. -/
theorem rayDistance (v : V) (s t : ℝ) :
    m.d (m.point (s • v)) (m.point (t • v)) = |t-s| * ‖v‖ := by
  have e := m.point_add v s (t-s)
  rw [show s + (t-s) = t by ring] at e
  rw [← e, m.step_distance, norm_smul, Real.norm_eq_abs]

theorem pointOnto : Function.Surjective m.point := by
  intro y
  obtain ⟨a,rfl⟩ : ∃ a : G, QuotientGroup.mk a = y := Quotient.exists_rep y
  obtain ⟨X,hX,k,hk,he⟩ := m.gauge.polar a
  refine ⟨h.q X,?_⟩
  change (QuotientGroup.mk (c.exp (m.sectionL (h.q X))) : G ⧸ K) = QuotientGroup.mk a
  rw [m.section_q X hX, he]
  apply QuotientGroup.eq.mpr
  simpa only [inv_mul_cancel_left] using hk

def coords (y : G ⧸ K) : V := (m.pointOnto y).choose

theorem point_coords (y : G ⧸ K) : m.point (m.coords y) = y :=
  (m.pointOnto y).choose_spec

theorem norm_coords (y : G ⧸ K) :
    ‖m.coords y‖ = m.d (QuotientGroup.mk (1 : G)) y := by
  rw [← m.point_norm, m.point_coords]

private theorem straight (u v : V) (hn : ‖u‖ = ‖v‖)
    (hs : m.d (QuotientGroup.mk (1 : G)) (m.shift u • m.point v) = ‖u‖ + ‖v‖) :
    u = v := by
  have he : m.sectionL u = m.sectionL v := by
    refine m.gauge.align (m.sectionL u) (m.sectionL v)
      (m.section_mem u) (m.section_mem v) ?_ ?_
    · simp only [m.q_section, hn]
    · rw [m.q_section, m.q_section]
      exact hs
  exact (m.q_section u).symm.trans ((congrArg h.q he).trans (m.q_section v))

theorem coords_point (v : V) : m.coords (m.point v) = v := by
  symm
  refine m.straight v (m.coords (m.point v)) ?_ ?_
  · rw [m.norm_coords, m.point_norm]
  · rw [m.point_coords, ← m.point_double, m.point_norm, m.norm_coords,
      m.point_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), two_mul]

theorem coords_origin : m.coords (QuotientGroup.mk (1 : G)) = 0 :=
  norm_eq_zero.mp ((m.norm_coords _).trans m.zero_origin)

private theorem midpoint {y z : G ⧸ K}
    (he : m.d (QuotientGroup.mk (1 : G)) y = m.d y z)
    (hs : m.d (QuotientGroup.mk (1 : G)) z =
      m.d (QuotientGroup.mk (1 : G)) y + m.d y z) :
    m.coords z = (2 : ℝ) • m.coords y := by
  let u := m.coords y
  let v := m.coords ((m.shift u)⁻¹ • z)
  have hu : m.point u = y := m.point_coords y
  have hv : m.shift u • m.point v = z := by
    unfold v
    rw [m.point_coords, smul_inv_smul]
  have h₁ : m.d (QuotientGroup.mk (1 : G)) y = ‖u‖ := (m.norm_coords y).symm
  have h₂ := m.step_distance u v
  rw [hv, hu] at h₂
  have eq : u = v := m.straight u v (by rw [← h₁, ← h₂, he])
    (by rw [hv, ← h₁, ← h₂, hs])
  change m.coords z = (2 : ℝ) • u
  rw [← hv, ← eq, ← m.point_double, m.coords_point]

/-- Descent of a differential through a local coordinate change whose
strict differential at the origin is the identity. -/
private theorem descendDerivative {A : E → E} {F : E → V} {q : E →L[ℝ] V}
    (hA : HasStrictFDerivAt A ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) 0)
    (h0 : A 0 = 0) (hF : ∀ᶠ x in 𝓝 (0 : E), F (A x) = q x) :
    HasFDerivAt F q 0 := by
  letI : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm : Filter.map A (𝓝 0) = 𝓝 0 := by
    rw [hA.map_nhds_eq_of_equiv, h0]
  have F0 := hF.self_of_nhds
  rw [h0, map_zero] at F0
  have da : HasFDerivAt A (ContinuousLinearMap.id ℝ E) 0 := hA.hasFDerivAt
  have dq : HasFDerivAt (q ∘ A) q 0 := q.hasFDerivAt.comp 0 da
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, F0, sub_zero]
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro ε hε
  have p : ∀ᶠ x in 𝓝 (0 : E), ‖A x - x‖ ≤ (1/2 : ℝ) * ‖x‖ := by
    simpa only [zero_add, h0, sub_zero, ContinuousLinearMap.id_apply] using
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp da).def
        (show (0 : ℝ) < 1/2 by norm_num)
  have r : ∀ᶠ x in 𝓝 (0 : E), ‖q (A x) - q x‖ ≤ ε/2 * ‖x‖ := by
    simpa only [zero_add, Function.comp_apply, h0, map_zero, sub_zero] using
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp dq).def (half_pos hε)
  rw [← hm]
  change ∀ᶠ x in 𝓝 (0 : E), ‖F (A x) - q (A x)‖ ≤ ε * ‖A x‖
  filter_upwards [hF, p, r] with x hx hp hr
  rw [hx, norm_sub_rev]
  refine hr.trans ?_
  have e := norm_sub_norm_le x (A x)
  rw [norm_sub_rev] at e
  have hi : ‖x‖ / 2 ≤ ‖A x‖ := by linarith only [hp, e]
  calc
    ε / 2 * ‖x‖ = ε * (‖x‖ / 2) := by ring
    _ ≤ ε * ‖A x‖ := mul_le_mul_of_nonneg_left hi hε.le

/-- In exponential coordinates on G the derivative of the quotient
normal logarithm is the given tangent quotient q. -/
private theorem coordsDerivative :
    HasFDerivAt (fun X => m.coords (QuotientGroup.mk (c.exp X))) h.q (0 : E) := by
  let P := m.sectionL.comp h.q
  let Q := ContinuousLinearMap.id ℝ E - P
  let A := P.prod Q
  let f : E → E := mulLog c ∘ A
  let v := fun x : E => c.exp (P x) * c.exp (Q x)
  have d : HasStrictFDerivAt (mulLog c) (fderiv ℂ (mulLog c) 0) 0 :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      ((mulLogSmooth c).mono fun _ hu => hu.1.hasFDerivAt)
      (mulLogSmooth c).self_of_nhds.2.continuousAt
  rw [(dMulLog c).fderiv] at d
  let S := (ContinuousLinearMap.fst ℂ E E + ContinuousLinearMap.snd ℂ E E).restrictScalars ℝ
  have dd : HasStrictFDerivAt (mulLog c) S (A 0) := by
    rw [map_zero]
    exact d.restrictScalars ℝ
  let e := ContinuousLinearEquiv.refl ℝ E
  have de : S.comp A = (e : E →L[ℝ] E) := by
    ext x
    change P x + (x - P x) = x
    rw [add_comm, sub_add_cancel]
  have df : HasStrictFDerivAt f (e : E →L[ℝ] E) 0 := by
    rw [← de]
    exact dd.comp (0 : E) A.hasStrictFDerivAt
  have f0 : f 0 = 0 := by
    change c.exp.symm (c.exp (P 0) * c.exp (Q 0)) = 0
    rw [map_zero, map_zero, c.exp_zero, one_mul, logOne c]
  refine descendDerivative df f0 ?_
  have hv : Continuous v := ((expContinuous c).comp P.continuous).mul
    ((expContinuous c).comp Q.continuous)
  have ht : ∀ᶠ x in 𝓝 (0 : E), v x ∈ c.exp.target :=
    (hv.tendsto 0).eventually (c.exp.open_target.mem_nhds (by
      simpa only [v, map_zero, c.exp_zero, one_mul] using oneTarget c))
  filter_upwards [ht] with x hx
  have hk : Q x ∈ c.realLie K := by
    apply (h.kernel _).mp
    change h.q (x - m.sectionL (h.q x)) = 0
    rw [map_sub, m.q_section, sub_self]
  have hk' : c.exp (Q x) ∈ K := by simpa only [one_smul] using hk 1
  have he : (QuotientGroup.mk (v x) : G ⧸ K) = m.point (h.q x) := by
    symm
    change (QuotientGroup.mk (c.exp (P x)) : G ⧸ K) =
      QuotientGroup.mk (c.exp (P x) * c.exp (Q x))
    apply QuotientGroup.eq.mpr
    simpa only [inv_mul_cancel_left] using hk'
  change m.coords (QuotientGroup.mk (c.exp (c.exp.symm (v x)))) = h.q x
  rw [c.exp.right_inv hx, he, m.coords_point]

private theorem tangentDistance (u v : V) :
    Tendsto (fun t : ℝ => |t|⁻¹ * m.d (m.point (t • u)) (m.point (t • v)))
      (𝓝[≠] 0) (𝓝 ‖v-u‖) := by
  let W : E × E := (-m.sectionL u, m.sectionL v)
  let R := fun t : ℝ => mulLog c (t • W)
  have dR : HasDerivAt R (-m.sectionL u + m.sectionL v) 0 := by
    have de : HasFDerivAt (mulLog c)
        ((ContinuousLinearMap.fst ℂ E E + ContinuousLinearMap.snd ℂ E E).restrictScalars ℝ)
        ((0 : ℝ) • W) := by
      rw [zero_smul]
      exact (dMulLog c).restrictScalars ℝ
    exact de.comp_hasDerivAt (0 : ℝ) (rayD W)
  have r0 : R 0 = 0 := by
    unfold R
    rw [zero_smul]
    change c.exp.symm (c.exp 0 * c.exp 0) = 0
    rw [c.exp_zero, one_mul, logOne c]
  let U : ℝ → V := fun t => m.coords (QuotientGroup.mk (c.exp (R t)))
  have hU : HasDerivAt U (v-u) 0 := by
    have hd : HasFDerivAt (fun X => m.coords (QuotientGroup.mk (c.exp X))) h.q (R 0) := by
      rw [r0]
      exact m.coordsDerivative
    have h' : HasDerivAt U (h.q (-m.sectionL u + m.sectionL v)) 0 :=
      hd.comp_hasDerivAt (0 : ℝ) dR
    rw [map_add, map_neg, m.q_section, m.q_section, add_comm, ← sub_eq_add_neg] at h'
    exact h'
  have U0 : U 0 = 0 := by
    unfold U
    rw [r0, c.exp_zero, m.coords_origin]
  have lim := (hasDerivAt_iff_tendsto_slope_zero.mp hU).norm
  simp only [zero_add, add_zero, U0, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv] at lim
  refine lim.congr' ?_
  have hv : Continuous (fun t : ℝ =>
      c.exp (t • (-m.sectionL u)) * c.exp (t • m.sectionL v)) :=
    ((expContinuous c).comp (continuous_id.smul continuous_const)).mul
      ((expContinuous c).comp (continuous_id.smul continuous_const))
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ),
      c.exp (t • (-m.sectionL u)) * c.exp (t • m.sectionL v) ∈ c.exp.target :=
    (hv.tendsto 0).eventually (c.exp.open_target.mem_nhds (by
      simpa only [zero_smul, c.exp_zero, one_mul] using oneTarget c))
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with t ht'
  have neg : c.exp (t • (-m.sectionL u)) = (c.exp (m.sectionL (t • u)))⁻¹ := by
    rw [map_smul, smul_neg, ← neg_smul]
    apply mul_left_cancel (a := c.exp (t • m.sectionL u))
    rw [← c.exp_add, add_neg_cancel, zero_smul, c.exp_zero, mul_inv_cancel]
  have et : c.exp (R t) = (m.shift (t • u))⁻¹ * m.shift (t • v) := by
    change c.exp (c.exp.symm (c.exp (t • (-m.sectionL u)) * c.exp (t • m.sectionL v))) =
      (c.exp (m.sectionL (t • u)))⁻¹ * c.exp (m.sectionL (t • v))
    rw [c.exp.right_inv ht', neg, map_smul m.sectionL t v]
  change |t|⁻¹ * ‖m.coords (QuotientGroup.mk (c.exp (R t)))‖ =
    |t|⁻¹ * m.d (QuotientGroup.mk (m.shift (t • u)))
      (QuotientGroup.mk (m.shift (t • v)))
  rw [m.norm_coords, et, ← m.move]

private def rotate (a : G) (v : V) : V := m.coords (a • m.point v)

private theorem point_rotate (a : G) (v : V) :
    m.point (m.rotate a v) = a • m.point v := m.point_coords _

private theorem fixed_radius (a : G)
    (ha : a • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk (1 : G))
    (y : G ⧸ K) :
    m.d (QuotientGroup.mk (1 : G)) (a • y) = m.d (QuotientGroup.mk (1 : G)) y := by
  have e := m.invariant a (QuotientGroup.mk (1 : G)) y
  rw [ha] at e
  exact e

private theorem norm_rotate (a : G)
    (ha : a • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk (1 : G))
    (v : V) : ‖m.rotate a v‖ = ‖v‖ := by
  rw [rotate, m.norm_coords, m.fixed_radius a ha, m.point_norm]

private theorem rotate_two (a : G)
    (ha : a • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk (1 : G))
    (v : V) : m.rotate a ((2 : ℝ) • v) = (2 : ℝ) • m.rotate a v := by
  have he : m.d (m.point v) (m.point ((2 : ℝ) • v)) = ‖v‖ := by
    simpa only [one_smul, show (2 : ℝ) - 1 = 1 by norm_num, abs_one, one_mul]
      using m.rayDistance v 1 2
  unfold rotate
  apply m.midpoint
  · rw [m.fixed_radius a ha, m.invariant, m.point_norm, he]
  · rw [m.fixed_radius a ha, m.fixed_radius a ha, m.invariant, m.point_norm,
      m.point_norm, he, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), two_mul]

private theorem rotate_dyadic (a : G)
    (ha : a • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk (1 : G))
    (n : ℕ) (v : V) :
    m.rotate a (((2 : ℝ)⁻¹)^n • v) = ((2 : ℝ)⁻¹)^n • m.rotate a v := by
  have half (u : V) : m.rotate a ((2 : ℝ)⁻¹ • u) = (2 : ℝ)⁻¹ • m.rotate a u := by
    have e := congrArg (fun w : V => (2 : ℝ)⁻¹ • w)
      (m.rotate_two a ha ((2 : ℝ)⁻¹ • u))
    have nz : (2 : ℝ) ≠ 0 := by norm_num
    simpa only [smul_smul, mul_inv_cancel₀ nz, inv_mul_cancel₀ nz, one_smul] using e.symm
  induction n with
  | zero => simp only [pow_zero, one_smul]
  | succ n ih => rw [pow_succ', mul_smul, half, ih, mul_smul]

private theorem norm_rotate_sub (a : G)
    (ha : a • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk (1 : G))
    (u v : V) : ‖m.rotate a u - m.rotate a v‖ = ‖u-v‖ := by
  have t : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹)^n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),?_⟩
    exact Eventually.of_forall fun n => pow_ne_zero n (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
  apply tendsto_nhds_unique ((m.tangentDistance (m.rotate a v) (m.rotate a u)).comp t)
  refine ((m.tangentDistance v u).comp t).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, ← m.rotate_dyadic a ha, m.point_rotate, m.invariant]

private theorem inner_rotate (a : G)
    (ha : a • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk (1 : G))
    (u v : V) : inner ℝ (m.rotate a u) (m.rotate a v) = inner ℝ u v := by
  have e : ‖m.rotate a u - m.rotate a v‖^2 = ‖u-v‖^2 :=
    congrArg (fun r : ℝ => r^2) (m.norm_rotate_sub a ha u v)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at e
  simp only [inner_sub_left, inner_sub_right] at e
  simp only [real_inner_self_eq_norm_sq, m.norm_rotate a ha] at e
  linarith only [e, real_inner_comm (m.rotate a u) (m.rotate a v), real_inner_comm u v]

private theorem rotate_ext (a : G) {u v : V}
    (e : ∀ w, inner ℝ u (m.rotate a w) = inner ℝ v (m.rotate a w)) : u = v := by
  have h' := e (m.coords (a⁻¹ • m.point (u-v)))
  unfold rotate at h'
  rw [m.point_coords, smul_inv_smul, m.coords_point] at h'
  have hz : ‖u-v‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, h', sub_self]
  by_contra hn
  exact (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2).ne' hz

private theorem linear_at_origin (a : G)
    (ha : a • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk (1 : G)) :
    ∃ L : V →L[ℝ] V, (∀ v, ‖L v‖ = ‖v‖) ∧ ∀ y, m.coords (a • y) = L (m.coords y) := by
  letI : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_surjective h.q.toLinearMap h.onto
  let T : V →ₗ[ℝ] V := {
    toFun := m.rotate a
    map_add' := by
      intro u v
      apply m.rotate_ext a
      intro w
      simp only [inner_add_left, m.inner_rotate a ha]
    map_smul' := by
      intro r u
      change m.rotate a (r • u) = r • m.rotate a u
      apply m.rotate_ext a
      intro w
      simp only [real_inner_smul_left, m.inner_rotate a ha] }
  let L : V →L[ℝ] V := ⟨T,T.continuous_of_finiteDimensional⟩
  refine ⟨L,fun v => m.norm_rotate a ha v,?_⟩
  intro y
  change m.coords (a • y) = m.coords (a • m.point (m.coords y))
  rw [m.point_coords]

/-- In centered normal charts, left translation acts by a linear
isometry. The two representatives of the chart centers can be arbitrary. -/
theorem recenter (g a b : G)
    (hb : (QuotientGroup.mk b : G ⧸ K) = g • QuotientGroup.mk a) :
    ∃ L : V →L[ℝ] V, (∀ v, ‖L v‖ = ‖v‖) ∧
      ∀ y : G ⧸ K, m.coords (b⁻¹ • (g • y)) = L (m.coords (a⁻¹ • y)) := by
  let k := b⁻¹ * (g * a)
  have hk : k • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk (1 : G) := by
    have e : b • (QuotientGroup.mk (1 : G) : G ⧸ K) = g • QuotientGroup.mk a :=
      (act_origin (K := K) b).trans hb
    unfold k
    rw [mul_smul, mul_smul, act_origin a, ← e, inv_smul_smul]
  obtain ⟨L,hL,he⟩ := m.linear_at_origin k hk
  refine ⟨L,hL,?_⟩
  intro y
  rw [← he]
  unfold k
  rw [mul_smul, mul_smul, smul_inv_smul]

end CartanMetric
end ComplexFiberBundle.Analysis.HarmonicMaps.ImageBounds
end
