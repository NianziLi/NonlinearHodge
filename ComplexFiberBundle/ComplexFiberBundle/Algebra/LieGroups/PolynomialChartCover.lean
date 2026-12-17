import ComplexFiberBundle.Algebra.LieGroups.DerivedAdjointPolynomialMap
import ComplexFiberBundle.Algebra.LieGroups.ProperPolynomialRestriction
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Ring

noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold Topology Classical
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Algebra.LieAlgebras.MatrixLie

namespace ComplexFiberBundle.Algebra.LieGroups

open PolynomialLocus

set_option maxHeartbeats 2400000

/- Li–Sheng, Nonlinear Riemann–Hilbert correspondence, arXiv 2602.13838v3,
proof of Lemma 3.23 near line 1455. This file proves the finiteness step
in identity coordinates. The proper polynomial restriction is applied to
the polynomial composite in the vector space. This permits the subgroup
to retain its induced topology and its given identity chart. -/

private lemma polynomialEvaluationSmooth {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) :
    ContDiff ℂ ⊤ (fun x : Space n => MvPolynomial.eval x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    have h : ContDiff ℂ ⊤ (id : Space n → Space n) := contDiff_id
    exact hp.mul ((contDiff_pi.mp h) i)

private lemma coordinateDimension (n : ℕ) : Module.finrank ℂ (Space n) = n := by
  change Module.finrank ℂ (Fin n → ℂ) = n
  simp

/-- Apply the proper restriction theorem to the polynomial on its actual
coordinate space, equipped temporarily with the additive group law. -/
private lemma coordinateRestriction {n : ℕ} (g : Space n → Space n)
    (hpoly : ∃ Q : Fin n → MvPolynomial (Fin n) ℂ,
      ∀ x : Space n, ∀ i, g x i = MvPolynomial.eval x (Q i))
    (h0 : HasFDerivAt g (ContinuousLinearMap.id ℂ (Space n)) 0) :
    ∃ b : Space n → ℂ, Differentiable ℂ b ∧
      let U := {z | b z ≠ 0}
      IsOpen U ∧ (g ⁻¹' U).Nonempty ∧
      (∀ K : Set (Space n), IsCompact K → K ⊆ U → IsCompact (g ⁻¹' K)) ∧
      (∀ x ∈ g ⁻¹' U, ∃ s : Space n → Space n,
        DifferentiableAt ℂ s (g x) ∧
        (∀ᶠ y in 𝓝 x, s (g y) = y) ∧
        (∀ᶠ y in 𝓝 (g x), g (s y) = y)) ∧
      ∀ z ∈ U, (g ⁻¹' {z}).Finite := by
  have hg : ContDiff ℂ ⊤ g := by
    obtain ⟨Q, hQ⟩ := hpoly
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℂ ⊤ (fun x => g x i)
    simp only [hQ]
    exact polynomialEvaluationSmooth (Q i)
  letI : Group (Space n) := inferInstanceAs (Group (Multiplicative (Space n)))
  letI : LieGroup 𝓘(ℂ,Space n) ⊤ (Space n) := by
    letI : IsManifold 𝓘(ℂ,Space n) ⊤ (Space n) := inferInstance
    have ha : ContMDiff (𝓘(ℂ,Space n).prod 𝓘(ℂ,Space n)) 𝓘(ℂ,Space n) ⊤
        (fun z : Space n × Space n => z.1 + z.2) :=
      contMDiff_fst.add contMDiff_snd
    have hi : ContMDiff 𝓘(ℂ,Space n) 𝓘(ℂ,Space n) ⊤
        (fun z : Space n => -z) := contMDiff_id.neg
    exact { contMDiff_mul := ha, contMDiff_inv := hi }
  obtain ⟨b, hb, hU, _, hne, hproper, hinv, hfin⟩ :=
    existsProperPolynomialRestriction (coordinateDimension n) g
      (id : Space n → Space n) (contMDiff_iff_contDiff.mpr hg)
      contMDiff_id hpoly ⟨ContinuousLinearEquiv.refl ℂ (Space n), h0⟩
  refine ⟨b, (contMDiff_iff_contDiff.mp hb).differentiable (by simp),
    hU, hne, hproper, ?_, hfin⟩
  intro x hx
  obtain ⟨s, hs, hl, hr⟩ := hinv x hx
  exact ⟨s, (contMDiffAt_iff_contDiffAt.mp hs).differentiableAt (by simp), hl, hr⟩

private lemma leftInverseFromSection
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P]
    (hdim : Module.finrank ℂ E = Module.finrank ℂ P)
    (f : E → P) (k : P → E) (z : P)
    (hf : ContDiffAt ℂ ∞ f 0) (hk : DifferentiableAt ℂ k z)
    (hk0 : k z = 0) (hr : f ∘ k =ᶠ[𝓝 z] id) :
    ∃ r : P → E, ∀ᶠ w in 𝓝 (0 : E), r (f w) = w := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let A := fderiv ℂ f 0
  have hd : HasFDerivAt f A (k z) := by
    rw [hk0]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hid : HasFDerivAt (id : P → P) (ContinuousLinearMap.id ℂ P) z :=
    (ContinuousLinearMap.id ℂ P).hasFDerivAt
  have he := (hd.comp z hk.hasFDerivAt).unique (hid.congr_of_eventuallyEq hr)
  have hsur : Surjective A.toLinearMap := by
    intro y
    exact ⟨fderiv ℂ k z y, congrArg (fun T : P →L[ℂ] P => T y) he⟩
  have hiff : Injective A.toLinearMap ↔ Surjective A.toLinearMap := by
    apply LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    exact hdim
  let e := (LinearEquiv.ofBijective A.toLinearMap
    ⟨hiff.mpr hsur, hsur⟩).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt f (e : E →L[ℂ] P) 0 := by
    rw [hk0] at hd
    have hcoe : (e : E →L[ℂ] P) = A :=
      ContinuousLinearMap.ext (fun _ => rfl)
    rw [hcoe]
    exact hf.hasStrictFDerivAt hd (by simp)
  exact ⟨hs.localInverse f e 0, hs.eventually_left_inverse⟩

section Coordinates

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {D : Type*} [Group D] [TopologicalSpace D]
  [IsTopologicalGroup D]

/-- A local inverse of the composite gives a local section of the first map.
The differential of the second map is onto and hence invertible by dimension. -/
private lemma sectionAtRegularPoint
    (d : IdentityChart D E) (hdim : Module.finrank ℂ E = n)
    (Φ : Space n → D) (p : D → Space n)
    (hΦ : Continuous Φ) (hp : Continuous p)
    (hΦd : ∀ x, DifferentiableAt ℂ (fun y => d.read ((Φ x)⁻¹ * Φ y)) x)
    (hpd : ∀ y, ContDiffAt ℂ ∞ (fun w => p (y * d.pt w)) 0)
    (x : Space n) (s : Space n → Space n)
    (hs : DifferentiableAt ℂ s (p (Φ x)))
    (hl : ∀ᶠ t in 𝓝 x, s (p (Φ t)) = t)
    (hr : ∀ᶠ z in 𝓝 (p (Φ x)), p (Φ (s z)) = z) :
    ∃ l : D → Space n, ContinuousAt l (Φ x) ∧ l (Φ x) = x ∧
      ∀ᶠ y in 𝓝 (Φ x), Φ (l y) = y := by
  let a := Φ x
  let z := p a
  let u : D → E := fun y => d.read (a⁻¹ * y)
  let f : E → Space n := fun w => p (a * d.pt w)
  let k : Space n → E := fun t => u (Φ (s t))
  have ht : Tendsto (fun y : D => a⁻¹ * y) (𝓝 a) (𝓝 1) := by
    have hc : Continuous (fun y : D => a⁻¹ * y) := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using hc.tendsto a
  have hu : Tendsto u (𝓝 a) (𝓝 0) := d.toZero.comp ht
  have hback : ∀ᶠ y in 𝓝 a, a * d.pt (u y) = y := by
    filter_upwards [ht.eventually d.pt_read] with y hy
    change a * d.pt (d.read (a⁻¹ * y)) = y
    rw [hy, mul_inv_cancel_left]
  have hsx : s z = x := hl.self_of_nhds
  have hk : DifferentiableAt ℂ k z := by
    have hd : DifferentiableAt ℂ (fun y => u (Φ y)) (s z) := by
      rw [hsx]
      exact hΦd x
    exact hd.comp z hs
  have hk0 : k z = 0 := by
    change d.read (a⁻¹ * Φ (s z)) = 0
    rw [hsx]
    change d.read (a⁻¹ * a) = 0
    rw [inv_mul_cancel, d.read_one]
  have hst : Tendsto s (𝓝 z) (𝓝 x) := by
    have t : Tendsto s (𝓝 z) (𝓝 (s z)) := hs.continuousAt
    rwa [hsx] at t
  have hft : Tendsto (fun t => Φ (s t)) (𝓝 z) (𝓝 a) :=
    (hΦ.tendsto x).comp hst
  have hfk : f ∘ k =ᶠ[𝓝 z] id := by
    filter_upwards [hft.eventually hback, hr] with t ht' ht''
    change p (a * d.pt (u (Φ (s t)))) = t
    rw [ht']
    exact ht''
  obtain ⟨r, hleft⟩ := leftInverseFromSection
    (hdim.trans (coordinateDimension n).symm) f k z (hpd a) hk hk0 hfk
  refine ⟨s ∘ p, hs.continuousAt.comp hp.continuousAt, hsx, ?_⟩
  have hnear : Tendsto (fun y => Φ (s (p y))) (𝓝 a) (𝓝 a) :=
    hft.comp (hp.tendsto a)
  filter_upwards [hback, hnear.eventually hback, hu.eventually hleft,
    (hu.comp hnear).eventually hleft, (hp.tendsto a).eventually hr]
    with y hy hy' h1 h2 h3
  have he : f (u (Φ (s (p y)))) = f (u y) := by
    change p (a * d.pt (u (Φ (s (p y))))) = p (a * d.pt (u y))
    rw [hy', hy]
    exact h3
  have hu' : u (Φ (s (p y))) = u y :=
    h2.symm.trans ((congrArg r he).trans h1)
  exact hy'.symm.trans ((congrArg (fun w => a * d.pt w) hu').trans hy)

end Coordinates

/-- A continuous inverse germ on the sheet through the specified point. -/
theorem coveringSectionNear {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : Y → X} (hq : IsCoveringMap q) (y : Y) :
    ∃ s : X → Y, (∀ᶠ x in 𝓝 (q y), ContinuousAt s x) ∧
      (∀ᶠ z in 𝓝 y, s (q z) = z) ∧
      (∀ᶠ x in 𝓝 (q y), q (s x) = x) := by
  obtain ⟨e, h₁, h₂⟩ := hq.isLocalHomeomorph y
  have he : y ∈ e.source := by assumption
  have h : ∀ᶠ z in 𝓝 y, q z = e z := by
    filter_upwards [e.open_source.mem_nhds he] with z hz
    first
    | exact congrFun h₂ z
    | exact (congrFun h₂ z).symm
    | exact h₂ hz
    | exact (h₂ hz).symm
    | exact congrFun h₁ z
    | exact (congrFun h₁ z).symm
  have ht : q y ∈ e.target := by
    rw [h.self_of_nhds]
    exact e.map_source he
  have hs : Tendsto e.symm (𝓝 (q y)) (𝓝 y) := by
    have t : Tendsto e.symm (𝓝 (q y)) (𝓝 (e.symm (q y))) :=
      e.symm.continuousAt ht
    have hy : e.symm (q y) = y := by rw [h.self_of_nhds, e.left_inv he]
    rwa [hy] at t
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · filter_upwards [e.open_target.mem_nhds ht] with x hx
    exact e.symm.continuousAt hx
  · filter_upwards [e.open_source.mem_nhds he, h] with z hz hz'
    rw [hz', e.left_inv hz]
  · filter_upwards [e.open_target.mem_nhds ht, hs.eventually h] with x hx hx'
    exact hx'.trans (e.right_inv hx)

private lemma identityCoverHausdorff
    {E : Type*} [NormedAddCommGroup E]
    {D : Type*} [Group D] [TopologicalSpace D] (d : IdentityChart D E)
    {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    (q : V →* D) (hq : IsCoveringMap q) : T2Space V := by
  obtain ⟨s, _, hl, _⟩ := coveringSectionNear hq 1
  have ht : Tendsto q (𝓝 (1 : V)) (𝓝 (1 : D)) := by
    simpa only [map_one] using hq.continuous.tendsto (1 : V)
  have hsep (x : V) (hx : x ≠ 1) : ∃ U ∈ 𝓝 (1 : V), x ∉ U := by
    by_contra h
    have hin (U : Set V) (hU : U ∈ 𝓝 (1 : V)) : x ∈ U := by
      by_contra hn
      exact h ⟨U, hU, hn⟩
    have hz : d.read (q x) = 0 := by
      by_contra hn
      have hU : ({d.read (q x)} : Set E)ᶜ ∈ 𝓝 (0 : E) :=
        isClosed_singleton.isOpen_compl.mem_nhds (fun he => hn (Eq.symm he))
      have bad : d.read (q x) ∈ ({d.read (q x)} : Set E)ᶜ :=
        hin _ ((d.toZero.comp ht) hU)
      exact bad rfl
    have hq' : d.pt (d.read (q x)) = q x := hin _ (ht.eventually d.pt_read)
    rw [hz, d.pt_zero] at hq'
    have hsx : s (q x) = x := hin _ hl
    have he : q x = q 1 := hq'.symm.trans q.map_one.symm
    exact hx (hsx.symm.trans ((congrArg s he).trans hl.self_of_nhds))
  constructor
  intro x y hxy
  have hne : x * y⁻¹ ≠ 1 := by
    intro he
    exact hxy ((inv_mul_cancel_right x y).symm.trans
      ((congrArg (fun z => z * y) he).trans (one_mul y)))
  obtain ⟨U, hU, hn⟩ := hsep _ hne
  have hc : Continuous (fun p : V × V => (x * p.1⁻¹) * (p.2 * y⁻¹)) :=
    (continuous_const.mul continuous_fst.inv).mul (continuous_snd.mul continuous_const)
  have ht' : Tendsto (fun p : V × V => (x * p.1⁻¹) * (p.2 * y⁻¹))
      (𝓝 (x,y)) (𝓝 1) := by
    simpa only [mul_inv_cancel, one_mul] using hc.tendsto (x,y)
  have hN : {p : V × V | (x * p.1⁻¹) * (p.2 * y⁻¹) ∈ U} ∈ 𝓝 (x,y) := ht' hU
  rw [nhds_prod_eq] at hN
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hN
  obtain ⟨a, ha, hoa, hxa⟩ := mem_nhds_iff.mp hA
  obtain ⟨b, hb, hob, hyb⟩ := mem_nhds_iff.mp hB
  refine ⟨a, b, hoa, hob, hxa, hyb, Set.disjoint_left.mpr ?_⟩
  intro z hza hzb
  have hm : (x * z⁻¹) * (z * y⁻¹) ∈ U :=
    hAB (show (z,z) ∈ A ×ˢ B from ⟨ha hza, hb hzb⟩)
  rw [← mul_assoc, inv_mul_cancel_right] at hm
  exact hn hm

private lemma nearTwice {X : Type*} [TopologicalSpace X] {x : X} {p : X → Prop}
    (h : ∀ᶠ y in 𝓝 x, p y) : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, p z := by
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp h
  filter_upwards [ho.mem_nhds hx] with y hy
  exact mem_of_superset (ho.mem_nhds hy) hU

section Propagation

variable {Y : Type*} [TopologicalSpace Y]

private def cutSquare (b : Y → ℂ) (A : Set Y) (y : Y) : ℂ :=
  if y ∈ A then 0 else b y ^ 2

/-- Squaring makes the cut function differentiable at all zeros, including
zeros on the boundary of the chosen part of the nonvanishing locus. -/
private lemma cutSquareDifferentiable (b : Y → ℂ) (A : Set Y)
    (hloc : ∀ y, b y ≠ 0 → A ∈ 𝓝 y ∨ Aᶜ ∈ 𝓝 y)
    {u : ℂ → Y} {z : ℂ} (hu : ContinuousAt u z)
    (hd : DifferentiableAt ℂ (b ∘ u) z) :
    DifferentiableAt ℂ (cutSquare b A ∘ u) z := by
  let f := b ∘ u
  let g := cutSquare b A ∘ u
  by_cases h : f z = 0
  · let a : ℂ → ℂ := fun w => if u w ∈ A then 0 else f w
    have hg : g z = 0 := by
      change (if u z ∈ A then (0 : ℂ) else f z ^ 2) = 0
      simp [h]
    have hf0 : Tendsto f (𝓝[≠] z) (𝓝 0) := by
      have t : Tendsto f (𝓝 z) (𝓝 (f z)) := hd.continuousAt
      rw [h] at t
      exact t.mono_left nhdsWithin_le_nhds
    have ha : Tendsto a (𝓝[≠] z) (𝓝 0) := by
      intro S hS
      change ∀ᶠ w in 𝓝[≠] z, a w ∈ S
      filter_upwards [hf0 hS] with w hw
      by_cases hw' : u w ∈ A
      · rw [show a w = 0 from if_pos hw']
        exact mem_of_mem_nhds hS
      · rw [show a w = f w from if_neg hw']
        exact hw
    have hsl : Tendsto (slope f z) (𝓝[≠] z) (𝓝 (deriv f z)) :=
      hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
    have ht := hsl.mul ha
    rw [mul_zero] at ht
    have hder : HasDerivAt g 0 z := by
      apply hasDerivAt_iff_tendsto_slope.mpr
      refine ht.congr' ?_
      filter_upwards with w
      simp only [slope_def_field, h, hg, sub_zero]
      change f w / (w - z) * (if u w ∈ A then 0 else f w) =
        (if u w ∈ A then 0 else f w ^ 2) / (w - z)
      split_ifs <;> ring
    exact hder.differentiableAt
  · rcases hloc (u z) h with hA | hA
    · have hc : DifferentiableAt ℂ (fun _ : ℂ => (0 : ℂ)) z :=
        (differentiable_const (0 : ℂ)) z
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [hu hA] with w hw
      exact if_pos hw
    · refine (hd.pow 2).congr_of_eventuallyEq ?_
      filter_upwards [hu hA] with w hw
      exact if_neg hw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma zeroAcrossBall (b : Y → ℂ) (A : Set Y)
    (hloc : ∀ y, b y ≠ 0 → A ∈ 𝓝 y ∨ Aᶜ ∈ 𝓝 y)
    (c : E → Y) {r : ℝ}
    (hreg : ∀ w ∈ Metric.ball (0 : E) r,
      ContinuousAt c w ∧ DifferentiableAt ℂ (b ∘ c) w)
    {u v : E} (hu : u ∈ Metric.ball (0 : E) r) (hv : v ∈ Metric.ball (0 : E) r)
    (hz : ∀ᶠ w in 𝓝 u, cutSquare b A (c w) = 0) : cutSquare b A (c v) = 0 := by
  letI := NormedSpace.restrictScalars ℝ ℂ E
  let l : ℂ → E := fun z => u + z • (v - u)
  let U := l ⁻¹' Metric.ball (0 : E) r
  have hd : Differentiable ℂ l :=
    (differentiable_const u).add (differentiable_id.smul (differentiable_const (v - u)))
  have hl0 : l 0 = u := by simp [l]
  have hl1 : l 1 = v := by simp [l]
  have h0 : (0 : ℂ) ∈ U := by
    change l 0 ∈ Metric.ball (0 : E) r
    rwa [hl0]
  have h1 : (1 : ℂ) ∈ U := by
    change l 1 ∈ Metric.ball (0 : E) r
    rwa [hl1]
  have ho : IsOpen U := Metric.isOpen_ball.preimage hd.continuous
  have hsm (a : ℝ) (z : ℂ) : (a • z) • (v - u) = a • (z • (v - u)) := by
    rw [Algebra.smul_def, mul_smul] <;> rfl
  have hcv : Convex ℝ U := by
    intro z hz w hw a a' ha ha' haa
    have he : l (a • z + a' • w) = a • l z + a' • l w := by
      have hsum : a • u + a' • u = u := by rw [← add_smul, haa, one_smul]
      dsimp only [l]
      rw [add_smul, hsm, hsm, smul_add, smul_add, add_add_add_comm, hsum]
    change l (a • z + a' • w) ∈ Metric.ball (0 : E) r
    rw [he]
    exact (convex_ball (0 : E) r) hz hw ha ha' haa
  have hdiff : DifferentiableOn ℂ (fun z => cutSquare b A (c (l z))) U := by
    intro z hz
    obtain ⟨hc, hb⟩ := hreg (l z) hz
    exact (cutSquareDifferentiable b A hloc (u := c ∘ l)
      (hc.comp (hd z).continuousAt) (hb.comp z (hd z))).differentiableWithinAt
  have ht : Tendsto l (𝓝 (0 : ℂ)) (𝓝 u) := by
    simpa only [hl0] using hd.continuous.tendsto 0
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) U :=
    fun _ _ => analyticAt_const
  have heq : (fun z => cutSquare b A (c (l z))) =ᶠ[𝓝 (0 : ℂ)]
      (fun _ => (0 : ℂ)) := ht.eventually hz
  have h := (hdiff.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    hzero hcv.isPreconnected h0 heq h1
  change cutSquare b A (c (l 1)) = 0 at h
  rwa [hl1] at h

private lemma coversNonvanishing [ConnectedSpace Y]
    (b : Y → ℂ) (A : Set Y)
    (hchart : ∀ y : Y, ∃ c : E → Y,
      (∀ᶠ w in 𝓝 (0 : E), ContinuousAt c w ∧ DifferentiableAt ℂ (b ∘ c) w) ∧
      ∀ U ∈ 𝓝 (0 : E), c '' U ∈ 𝓝 y)
    (hloc : ∀ y, b y ≠ 0 → A ∈ 𝓝 y ∨ Aᶜ ∈ 𝓝 y)
    (hne : ∃ y, A ∈ 𝓝 y) : ∀ y, b y ≠ 0 → y ∈ A := by
  let Z := {y : Y | ∀ᶠ w in 𝓝 y, cutSquare b A w = 0}
  have ho : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact nearTwice (show ∀ᶠ w in 𝓝 y, cutSquare b A w = 0 from hy)
  have hc : IsOpen Zᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨c, hreg, hN⟩ := hchart y
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hreg
    have hB := hN _ (Metric.ball_mem_nhds (0 : E) hr)
    refine mem_of_superset hB ?_
    rintro _ ⟨u, hu, rfl⟩ hzu
    apply hy
    change {w : Y | cutSquare b A w = 0} ∈ 𝓝 y
    refine mem_of_superset hB ?_
    rintro _ ⟨v, hv, rfl⟩
    have hz : ∀ᶠ w in 𝓝 u, cutSquare b A (c w) = 0 :=
      (hball hu).1.eventually (show ∀ᶠ w in 𝓝 (c u), cutSquare b A w = 0 from hzu)
    exact zeroAcrossBall b A hloc c (fun _ hw => hball hw) hu hv hz
  obtain ⟨a, ha⟩ := hne
  have hza : a ∈ Z := by
    change ∀ᶠ w in 𝓝 a, cutSquare b A w = 0
    filter_upwards [ha] with w hw
    exact if_pos hw
  intro y hy
  have hzy : y ∈ Z := by
    by_contra hn
    have hsub : (univ : Set Y) ⊆ Z ∪ Zᶜ := fun z _ => Classical.em (z ∈ Z)
    obtain ⟨z, hz⟩ := isPreconnected_univ Z Zᶜ ho hc hsub
      ⟨a, mem_univ _, hza⟩ ⟨y, mem_univ _, hn⟩
    simp only [mem_inter_iff, mem_compl_iff, mem_univ, true_and] at hz
    exact hz.2 hz.1
  have he := (show ∀ᶠ w in 𝓝 y, cutSquare b A w = 0 from hzy).self_of_nhds
  by_contra hn
  exact pow_ne_zero 2 hy (by simpa only [cutSquare, if_neg hn] using he)

end Propagation

section CoverKernel

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {D : Type*} [Group D] [TopologicalSpace D]
  [IsTopologicalGroup D] {V : Type*} [Group V] [TopologicalSpace V]
  [IsTopologicalGroup V]

private lemma liftedRegularCoordinates (d : IdentityChart D E)
    (hpt : ∀ᶠ w in 𝓝 (0 : E), ContinuousAt d.pt w)
    (p : D → Space n) (hpd : ∀ y, ContDiffAt ℂ ∞ (fun w => p (y * d.pt w)) 0)
    (b : Space n → ℂ) (hb : Differentiable ℂ b)
    (q : V →* D) (hq : IsCoveringMap q) (y : V) :
    ∃ c : E → V,
      (∀ᶠ w in 𝓝 (0 : E), ContinuousAt c w ∧
        DifferentiableAt ℂ ((fun z => b (p (q z))) ∘ c) w) ∧
      ∀ U ∈ 𝓝 (0 : E), c '' U ∈ 𝓝 y := by
  obtain ⟨s, hs, hl, hr⟩ := coveringSectionNear hq y
  let k : E → D := fun w => q y * d.pt w
  have ht : Tendsto k (𝓝 0) (𝓝 (q y)) := by
    have h : Tendsto (fun _ : E => q y) (𝓝 0) (𝓝 (q y)) := tendsto_const_nhds
    simpa only [mul_one] using h.mul d.toOne
  have he : (fun w => b (p (q (s (k w))))) =ᶠ[𝓝 (0 : E)]
      (fun w => b (p (k w))) := by
    filter_upwards [ht.eventually hr] with w hw
    rw [hw]
  have h1 : ContDiffAt ℂ 1 (fun w => p (k w)) 0 := (hpd (q y)).of_le (by simp)
  have h2 : ∀ᶠ w in 𝓝 (0 : E), ContDiffAt ℂ 1 (fun v => p (k v)) w := by
    apply h1.eventually <;> simp
  refine ⟨s ∘ k, ?_, ?_⟩
  · filter_upwards [hpt, ht.eventually hs, h2, nearTwice he] with w hw hsw hd he'
    have hkw : ContinuousAt k w := continuousAt_const.mul hw
    refine ⟨hsw.comp hkw, ?_⟩
    exact ((hb (p (k w))).comp w (hd.differentiableAt (by simp))).congr_of_eventuallyEq he'
  · intro U hU
    have hc : Continuous (fun z => (q y)⁻¹ * q z) :=
      continuous_const.mul hq.continuous
    have hq' : Tendsto (fun z => (q y)⁻¹ * q z) (𝓝 y) (𝓝 1) := by
      simpa only [inv_mul_cancel] using hc.tendsto y
    filter_upwards [hl, hq'.eventually d.pt_read, (d.toZero.comp hq') hU]
      with z hz hread hw
    refine ⟨d.read ((q y)⁻¹ * q z), hw, ?_⟩
    change s (q y * d.pt (d.read ((q y)⁻¹ * q z))) = z
    rw [hread, mul_inv_cancel_left]
    exact hz

/-- Finiteness of a simply connected covering kernel from polynomial
coordinates in a genuine identity chart on the base group. -/
theorem finiteKernelInIdentityCoordinates [SimplyConnectedSpace V]
    (d : IdentityChart D E) (hdim : Module.finrank ℂ E = n)
    (hpt : ∀ᶠ w in 𝓝 (0 : E), ContinuousAt d.pt w)
    (Φ : Space n → D) (p : D → Space n)
    (hΦ : Continuous Φ)
    (hΦd : ∀ x, DifferentiableAt ℂ (fun y => d.read ((Φ x)⁻¹ * Φ y)) x)
    (hp : Continuous p)
    (hpd : ∀ y, ContDiffAt ℂ ∞ (fun w => p (y * d.pt w)) 0)
    (hΦ0 : Φ 0 = 1)
    (hpoly : ∃ Q : Fin n → MvPolynomial (Fin n) ℂ,
      ∀ x : Space n, ∀ i, p (Φ x) i = MvPolynomial.eval x (Q i))
    (h0 : HasFDerivAt (p ∘ Φ) (ContinuousLinearMap.id ℂ (Space n)) 0)
    (q : V →* D) (hq : IsCoveringMap q) : Finite q.ker := by
  obtain ⟨b, hb, hU, hne, hproper, hinv, hfin⟩ :=
    coordinateRestriction (p ∘ Φ) hpoly h0
  let U := {z : Space n | b z ≠ 0}
  let B : V → ℂ := fun y => b (p (q y))
  letI : T2Space V := identityCoverHausdorff d q hq
  let f : ContinuousMap (Space n) D := ⟨Φ, hΦ⟩
  have hbase : q 1 = f 0 := q.map_one.trans hΦ0.symm
  obtain ⟨L, ⟨_, hL'⟩, _⟩ := hq.existsUnique_continuousMap_lifts f 0 1 hbase
  have hL (x : Space n) : q (L x) = Φ x := congrFun hL' x
  have hop (x : Space n) (hx : p (Φ x) ∈ U) : range L ∈ 𝓝 (L x) := by
    obtain ⟨s, hs, hl, hr⟩ := hinv x hx
    obtain ⟨l, hc, he, hi⟩ := sectionAtRegularPoint d hdim Φ p hΦ hp hΦd hpd x s hs hl hr
    obtain ⟨r, _, hleft, _⟩ := coveringSectionNear hq (L x)
    have tq : Tendsto q (𝓝 (L x)) (𝓝 (Φ x)) := by
      rw [← hL x]
      exact hq.continuous.continuousAt
    have tl : Tendsto l (𝓝 (Φ x)) (𝓝 x) := by
      have h : Tendsto l (𝓝 (Φ x)) (𝓝 (l (Φ x))) := hc
      rwa [he] at h
    have tn : Tendsto (fun y => L (l (q y))) (𝓝 (L x)) (𝓝 (L x)) :=
      (L.continuous.tendsto x).comp (tl.comp tq)
    filter_upwards [hleft, tn.eventually hleft, tq.eventually hi] with y hy hy' hiy
    exact ⟨l (q y), hy'.symm.trans
      ((congrArg r ((hL (l (q y))).trans hiy)).trans hy)⟩
  have hloc : ∀ y, B y ≠ 0 → range L ∈ 𝓝 y ∨ (range L)ᶜ ∈ 𝓝 y := by
    intro y hy
    by_cases him : y ∈ range L
    · left
      obtain ⟨x, rfl⟩ := him
      apply hop x
      change b (p (q (L x))) ≠ 0 at hy
      rwa [hL x] at hy
    · right
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU (p (q y)) hy
      let K := Metric.closedBall (p (q y)) (r / 2)
      have hK : IsCompact K := isCompact_closedBall _ _
      have hsub : K ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
      have hn : K ∈ 𝓝 (p (q y)) := Metric.closedBall_mem_nhds _ (half_pos hr)
      have hclosed : IsClosed (L '' ((p ∘ Φ) ⁻¹' K)) :=
        ((hproper K hK hsub).image L.continuous).isClosed
      have hout : y ∉ L '' ((p ∘ Φ) ⁻¹' K) := by
        rintro ⟨x, _, hx⟩
        exact him ⟨x, hx⟩
      have hnear : ∀ᶠ z in 𝓝 y, p (q z) ∈ K := (hp.comp hq.continuous).continuousAt hn
      filter_upwards [hclosed.isOpen_compl.mem_nhds hout, hnear] with z hz hqz
      rintro ⟨x, rfl⟩
      apply hz
      refine ⟨x, ?_, rfl⟩
      change p (Φ x) ∈ K
      rw [← hL x]
      exact hqz
  obtain ⟨a, ha⟩ := hne
  have hit : ∀ y, B y ≠ 0 → y ∈ range L :=
    coversNonvanishing B (range L)
      (liftedRegularCoordinates d hpt p hpd b hb q hq) hloc ⟨L a, hop a ha⟩
  let K := L '' ((p ∘ Φ) ⁻¹' {p (Φ a)})
  have hK : K.Finite := (hfin (p (Φ a)) ha).image L
  letI : Fintype K := hK.fintype
  let t : q.ker → V := fun k => k.val * L a
  have ht (k : q.ker) : t k ∈ K := by
    have he : q (t k) = Φ a := by
      change q (k.val * L a) = Φ a
      rw [map_mul, show q k.val = 1 from k.property, one_mul, hL]
    have hn : B (t k) ≠ 0 := by
      change b (p (q (t k))) ≠ 0
      rw [he]
      exact ha
    obtain ⟨x, hx⟩ := hit _ hn
    refine ⟨x, ?_, hx⟩
    change p (Φ x) = p (Φ a)
    rw [← hL x, hx, he]
  refine Finite.of_injective (fun k : q.ker => (⟨t k, ht k⟩ : K)) ?_
  intro k l h
  apply Subtype.ext
  apply mul_right_cancel (b := L a)
  exact congrArg (fun z : K => z.val) h

end CoverKernel

end ComplexFiberBundle.Algebra.LieGroups

end