import ComplexFiberBundle.Geometry.PeriodMaps.PolarizedHodgeFibers

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate BigOperators
namespace NzLean.VariationNonabelianHodgeStructure
namespace PeriodCharts

section Orbits

variable {S : Type*} {k : ℕ} (A : S → HodgeFiber k)

def shift (m : ZVec k) (x : Point S k) : Point S k :=
  ⟨x.base, x.val + (A x.base).p (integerIn k m)⟩

def periodSetoid : Setoid (Point S k) where
  r x y := ∃ m, y = shift A m x
  iseqv := by
    constructor
    · intro x
      exact ⟨0, by simp [shift]⟩
    · rintro x y ⟨m, rfl⟩
      exact ⟨-m, by simp [shift, add_assoc]⟩
    · rintro x y z ⟨m, rfl⟩ ⟨n, rfl⟩
      exact ⟨m + n, by simp [shift, add_assoc]⟩

abbrev OrbitSpace := Quotient (periodSetoid A)

def orbitMap (x : Point S k) : OrbitSpace A := Quotient.mk _ x

theorem orbit_eq (x y : Point S k) :
    orbitMap A x = orbitMap A y ↔ ∃ m, y = shift A m x := by
  change Quotient.mk (periodSetoid A) x = Quotient.mk (periodSetoid A) y ↔
    (periodSetoid A).r x y
  exact ⟨Quotient.exact, Quotient.sound⟩

theorem orbit_onto : Function.Surjective (orbitMap A) := by
  intro y
  induction y using Quotient.inductionOn with
  | _ x => exact ⟨x, rfl⟩

end Orbits

/-- A simultaneous local integral marking and adapted holomorphic frame.
The maps flat, ff and bb convert the arbitrary pointwise labels into this
local frame. The two lattice conditions express preservation of the
integral lattice in both directions. The local frame on E is used only on
base.target. -/
structure Frame {S : Type*} {k : ℕ} [TopologicalSpace S]
    [TopologicalSpace (Point S k)] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A : S → HodgeFiber k) where
  base : OpenPartialHomeomorph S E
  coord : OpenPartialHomeomorph (Point S k) (E × D k)
  flat : S → (H k ≃L[ℂ] H k)
  ff : S → (D k ≃L[ℂ] D k)
  bb : S → (D k ≃L[ℂ] D k)
  loc : E → HodgeFiber k
  source_iff : ∀ b, b ∈ coord.source ↔ b.base ∈ base.source
  target_iff : ∀ z, z ∈ coord.target ↔ z.1 ∈ base.target
  coord_eq : ∀ b, b.base ∈ base.source → coord b = (base b.base, bb b.base b.val)
  integral_map : ∀ s ∈ base.source, ∀ m, ∃ n, flat s (integerIn k m) = integerIn k n
  integral_onto : ∀ s ∈ base.source, ∀ n, ∃ m, flat s (integerIn k m) = integerIn k n
  jchange : ∀ s ∈ base.source, ∀ u, (loc (base s)).j (ff s u) = flat s ((A s).j u)
  pchange : ∀ s ∈ base.source, ∀ v, (loc (base s)).p (flat s v) = bb s ((A s).p v)
  qchange : ∀ s ∈ base.source, ∀ v w,
    (loc (base s)).q (flat s v) (flat s w) = (A s).q v w
  qflat : ∀ x ∈ base.target, ∀ᶠ y in 𝓝 x, (loc y).q = (loc x).q
  jhol : ∀ x ∈ base.target, DifferentiableAt ℂ (fun y => (loc y).j) x
  phol : ∀ x ∈ base.target, DifferentiableAt ℂ (fun y => (loc y).p) x
  rhol : ∀ x ∈ base.target, DifferentiableAt ℂ (fun y => (loc y).r) x
  thol : ∀ x ∈ base.target, DifferentiableAt ℂ (fun y => (loc y).t) x

/-- Atlas data of the variation. The flat marking changes are locally
constant. The remaining changes are the holomorphic atlas conditions for
S, F and the quotient vector bundle B. -/
structure Variation (S E I : Type*) (k : ℕ) [TopologicalSpace S]
    [TopologicalSpace (Point S k)] [NormedAddCommGroup E] [NormedSpace ℂ E] where
  fiber : S → HodgeFiber k
  ch : I → Frame E fiber
  cover : ∀ s, ∃ i, s ∈ (ch i).base.source
  flatChange : ∀ i j s, s ∈ (ch i).base.source → s ∈ (ch j).base.source →
    ∀ᶠ t in 𝓝 s, ((ch i).flat t).symm.trans ((ch j).flat t) =
      ((ch i).flat s).symm.trans ((ch j).flat s)
  baseHol : ∀ i j x, x ∈ (ch i).base.target →
    (ch i).base.symm x ∈ (ch j).base.source →
    DifferentiableAt ℂ (fun y => (ch j).base ((ch i).base.symm y)) x
  fHol : ∀ i j x, x ∈ (ch i).base.target →
    (ch i).base.symm x ∈ (ch j).base.source → ∀ u : D k,
    DifferentiableAt ℂ (fun z : E × D k =>
      (ch j).ff ((ch i).base.symm z.1) (((ch i).ff ((ch i).base.symm z.1)).symm z.2)) (x, u)
  bHol : ∀ i j z, z ∈ (ch i).coord.target →
    (ch i).coord.symm z ∈ (ch j).coord.source →
    DifferentiableAt ℂ (fun w => (ch j).coord ((ch i).coord.symm w)) z

namespace Frame

variable {S E : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {A : S → HodgeFiber k} (c : Frame E A)

theorem polar_coord (s : S) (hs : s ∈ c.base.source) (b u : D k) :
    (c.loc (c.base s)).polar (c.bb s b) (c.ff s u) = (A s).polar b u := by
  have hb := (A s).pt b
  rw [← hb, ← c.pchange s hs, HodgeFiber.polar_p, HodgeFiber.polar_p,
    c.jchange s hs, c.qchange s hs]

theorem polar_hol {x : E} (hx : x ∈ c.base.target) (b : D k) :
    DifferentiableAt ℂ (fun z : E × D k => (c.loc z.1).polar z.2) (x, b) := by
  have hq : DifferentiableAt ℂ
      (fun y => (c.loc y).q.toContinuousLinearMap) x := by
    have h : DifferentiableAt ℂ
        (fun _ : E => (c.loc x).q.toContinuousLinearMap) x := by
      apply differentiableAt_const
    apply h.congr_of_eventuallyEq
    filter_upwards [c.qflat x hx] with y hy
    exact congrArg (fun q : H k ≃L[ℂ] (H k →L[ℂ] ℂ) => q.toContinuousLinearMap) hy
  have h1 : DifferentiableAt ℂ (fun z : E × D k => z.1) (x, b) := differentiableAt_fst
  have h2 : DifferentiableAt ℂ (fun z : E × D k => z.2) (x, b) := differentiableAt_snd
  have ht := ((c.thol x hx).comp (x, b) h1).clm_apply h2
  have hj := (c.jhol x hx).comp (x, b) h1
  have hqt := (hq.comp (x, b) h1).clm_apply ht
  have hpol := hqt.clm_comp hj
  exact hpol

theorem inverse_hol {x : E} (hx : x ∈ c.base.target) (l : Cov k) :
    DifferentiableAt ℂ (fun z : E × Cov k => (c.loc z.1).polar.symm z.2) (x, l) := by
  have hq : DifferentiableAt ℂ
      (fun y => (c.loc y).q.symm.toContinuousLinearMap) x := by
    have h : DifferentiableAt ℂ
        (fun _ : E => (c.loc x).q.symm.toContinuousLinearMap) x := by
      apply differentiableAt_const
    apply h.congr_of_eventuallyEq
    filter_upwards [c.qflat x hx] with y hy
    exact congrArg (fun q : H k ≃L[ℂ] (H k →L[ℂ] ℂ) => q.symm.toContinuousLinearMap) hy
  have h1 : DifferentiableAt ℂ (fun z : E × Cov k => z.1) (x, l) := differentiableAt_fst
  have h2 : DifferentiableAt ℂ (fun z : E × Cov k => z.2) (x, l) := differentiableAt_snd
  have hr' := (c.rhol x hx).comp (x, l) h1
  have hr := h2.clm_comp hr'
  have hp := (c.phol x hx).comp (x, l) h1
  have hqr := (hq.comp (x, l) h1).clm_apply hr
  have hinv := hp.clm_apply hqr
  exact hinv

/-- The global equivalence L in quotient and dual filtration coordinates.
The last conjunct tests all locally constant real bases. The real linear
equivalence T acts on all real linear combinations of the sections. -/
def IsPolar (L : S → (D k ≃ₗ[ℂ] Cov k)) (l : E → (D k ≃ₗ[ℂ] Cov k)) : Prop :=
  (∀ s ∈ c.base.source, ∀ b u, l (c.base s) (c.bb s b) (c.ff s u) = L s b u) ∧
  ∀ x ∈ c.base.target,
    (∀ v u, l x ((c.loc x).p v) u = (c.loc x).q v ((c.loc x).j u)) ∧
    (∀ b, DifferentiableAt ℂ (fun z : E × D k => l z.1 z.2) (x, b)) ∧
    (∀ f, DifferentiableAt ℂ (fun z : E × Cov k => (l z.1).symm z.2) (x, f)) ∧
    ∀ e : E → (RVec k ≃ₗ[ℝ] RVec k), (∀ᶠ y in 𝓝 x, e y = e x) →
      (∃ T : RVec k ≃ₗ[ℝ] Cov k, ∀ v, T v = l x ((c.loc x).p (realIn k (e x v)))) ∧
      ∀ v, DifferentiableAt ℂ (fun y => l y ((c.loc y).p (realIn k (e y v)))) x

theorem isPolar : c.IsPolar (fun s => (A s).polar) (fun x => (c.loc x).polar) := by
  refine ⟨c.polar_coord, ?_⟩
  intro x hx
  refine ⟨(c.loc x).polar_p, c.polar_hol hx, c.inverse_hol hx, ?_⟩
  intro e he
  refine ⟨(c.loc x).real_frame (e x), ?_⟩
  intro v
  have hv : DifferentiableAt ℂ (fun y => realIn k (e y v)) x := by
    have h : DifferentiableAt ℂ (fun _ : E => realIn k (e x v)) x := by
      apply differentiableAt_const
    apply h.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    exact congrArg (fun f : RVec k ≃ₗ[ℝ] RVec k => realIn k (f v)) hy
  have hp := (c.phol x hx).clm_apply hv
  have hid : DifferentiableAt ℂ (fun y : E => y) x := by apply differentiableAt_id
  exact (c.polar_hol hx ((c.loc x).p (realIn k (e x v)))).comp x (hid.prodMk hp)

/-- A local flat integral basis is an integral change of marking which
is constant near the point in flat coordinates. The images of its columns
are the images of the standard real basis under T. -/
def IntegralFrames (l : E → (D k ≃ₗ[ℂ] Cov k)) : Prop :=
  ∀ x ∈ c.base.target, ∀ e : E → (ZVec k ≃ₗ[ℤ] ZVec k),
    (∀ᶠ y in 𝓝 x, e y = e x) →
    (∃ T : RVec k ≃ₗ[ℝ] Cov k, ∀ m : ZVec k,
      T (integerReal k m) = l x ((c.loc x).p (integerIn k (e x m)))) ∧
    ∀ m : ZVec k, DifferentiableAt ℂ
      (fun y => l y ((c.loc y).p (integerIn k (e y m)))) x

theorem integral_frames : c.IntegralFrames (fun x => (c.loc x).polar) := by
  intro x hx e he
  have he' : ∀ᶠ y in 𝓝 x, integralBasis (e y) = integralBasis (e x) := by
    filter_upwards [he] with y hy
    rw [hy]
  obtain ⟨⟨T, hT⟩, hhol⟩ :=
    (c.isPolar.2 x hx).2.2.2 (fun y => integralBasis (e y)) he'
  refine ⟨⟨T, ?_⟩, ?_⟩
  · intro m
    have h := hT (integerReal k m)
    simp only [integralBasis_apply] at h
    exact h
  · intro m
    have h := hhol (integerReal k m)
    simp only [integralBasis_apply] at h
    exact h

/-- Translation by a fixed integral combination of the holomorphic periods. -/
def slide (n : ZVec k) (z : E × D k) : E × D k :=
  (z.1, z.2 + (c.loc z.1).p (integerIn k n))

theorem slide_coord {b : Point S k} (hb : b.base ∈ c.base.source)
    {m n : ZVec k} (hm : c.flat b.base (integerIn k m) = integerIn k n) :
    c.coord (shift A m b) = c.slide n (c.coord b) := by
  have hs : (shift A m b).base ∈ c.base.source := hb
  rw [c.coord_eq (shift A m b) hs, c.coord_eq b hb]
  change (c.base b.base, c.bb b.base (b.val + (A b.base).p (integerIn k m))) =
    (c.base b.base, c.bb b.base b.val + (c.loc (c.base b.base)).p (integerIn k n))
  rw [map_add, ← hm, c.pchange b.base hb]

theorem same_orbit {b d : Point S k} (hb : b ∈ c.coord.source)
    (he : orbitMap A b = orbitMap A d) :
    d ∈ c.coord.source ∧ ∃ n, c.coord d = c.slide n (c.coord b) := by
  obtain ⟨m, rfl⟩ := (orbit_eq A b d).mp he
  have hs := (c.source_iff b).mp hb
  obtain ⟨n, hn⟩ := c.integral_map b.base hs m
  exact ⟨(c.source_iff (shift A m b)).mpr hs, n, c.slide_coord hs hn⟩

theorem orbit_slide (n : ZVec k) {b : Point S k} (hb : b ∈ c.coord.source) :
    orbitMap A (c.coord.symm (c.slide n (c.coord b))) = orbitMap A b := by
  have hs := (c.source_iff b).mp hb
  obtain ⟨m, hm⟩ := c.integral_onto b.base hs n
  have ht := (c.source_iff (shift A m b)).mpr hs
  rw [← c.slide_coord hs hm, c.coord.left_inv ht]
  exact ((orbit_eq A b (shift A m b)).mpr ⟨m, rfl⟩).symm

theorem orbit_slide_target (n : ZVec k) {z : E × D k} (hz : z ∈ c.coord.target) :
    orbitMap A (c.coord.symm (c.slide n z)) = orbitMap A (c.coord.symm z) := by
  have h := c.orbit_slide n (c.coord.map_target hz)
  rw [c.coord.right_inv hz] at h
  exact h

theorem slide_diff (n : ZVec k) {z : E × D k} (hz : z ∈ c.coord.target) :
    DifferentiableAt ℂ (c.slide n) z := by
  have h1 : DifferentiableAt ℂ (fun w : E × D k => w.1) z := differentiableAt_fst
  have h2 : DifferentiableAt ℂ (fun w : E × D k => w.2) z := differentiableAt_snd
  have hn : DifferentiableAt ℂ (fun _ : E × D k => integerIn k n) z := by
    apply differentiableAt_const
  have hp := (c.phol z.1 ((c.target_iff z).mp hz)).comp z h1
  exact h1.prodMk (h2.add (hp.clm_apply hn))

def box (x : E × D k) : Set (E × D k) :=
  {y | ‖(c.loc x.1).realLift‖ * ‖(c.loc x.1).p - (c.loc y.1).p‖ * ‖realCLM k‖ <
      (1 : ℝ) / 2 ∧ ‖(c.loc x.1).realLift‖ * ‖y.2 - x.2‖ < (1 : ℝ) / 4}

theorem box_mem {x : E × D k} (hx : x ∈ c.coord.target) : c.box x ∈ 𝓝 x := by
  let a := c.loc x.1
  have h1 : ContinuousAt (fun y : E × D k => y.1) x := continuous_fst.continuousAt
  have h2 : ContinuousAt (fun y : E × D k => y.2) x := continuous_snd.continuousAt
  have hp : ContinuousAt (fun y : E × D k => (c.loc y.1).p) x :=
    (c.phol x.1 ((c.target_iff x).mp hx)).continuousAt.comp h1
  have hK : ContinuousAt (fun _ : E × D k => ‖a.realLift‖) x := continuous_const.continuousAt
  have hA : ContinuousAt (fun _ : E × D k => a.p) x := continuous_const.continuousAt
  have hC : ContinuousAt (fun _ : E × D k => ‖realCLM k‖) x := continuous_const.continuousAt
  have hw : ContinuousAt (fun _ : E × D k => x.2) x := continuous_const.continuousAt
  have he : ContinuousAt (fun y : E × D k =>
      ‖a.realLift‖ * ‖a.p - (c.loc y.1).p‖ * ‖realCLM k‖) x :=
    (hK.mul (hA.sub hp).norm).mul hC
  have hb : ContinuousAt (fun y : E × D k => ‖a.realLift‖ * ‖y.2 - x.2‖) x :=
    hK.mul (h2.sub hw).norm
  have he0 : ‖a.realLift‖ * ‖a.p - (c.loc x.1).p‖ * ‖realCLM k‖ <
      (1 : ℝ) / 2 := by norm_num [a]
  have hb0 : ‖a.realLift‖ * ‖x.2 - x.2‖ < (1 : ℝ) / 4 := by norm_num
  filter_upwards [he.eventually_mem (Iio_mem_nhds he0),
    hb.eventually_mem (Iio_mem_nhds hb0)] with y hy hy'
  exact ⟨hy, hy'⟩

theorem local_injective {b : Point S k} (hb : b ∈ c.coord.source) :
    ∃ U : Set (Point S k), b ∈ U ∧ IsOpen U ∧ InjOn (orbitMap A) U := by
  have hn : c.coord.source ∩ (c.coord ⁻¹' c.box (c.coord b)) ∈ 𝓝 b :=
    inter_mem (c.coord.open_source.mem_nhds hb)
      ((c.coord.continuousAt hb).eventually_mem (c.box_mem (c.coord.map_source hb)))
  obtain ⟨U, hsub, hopen, hmem⟩ := mem_nhds_iff.mp hn
  refine ⟨U, hmem, hopen, ?_⟩
  intro u hu v hv he
  have hu0 : u ∈ c.coord.source := (hsub hu).1
  have hv0 : v ∈ c.coord.source := (hsub hv).1
  have hu1 : c.coord u ∈ c.box (c.coord b) := (hsub hu).2
  have hv1 : c.coord v ∈ c.box (c.coord b) := (hsub hv).2
  obtain ⟨_, n, hn'⟩ := c.same_orbit hu0 he
  have hfst := congrArg Prod.fst hn'
  change (c.coord v).1 = (c.coord u).1 at hfst
  have hsnd := congrArg Prod.snd hn'
  change (c.coord v).2 = (c.coord u).2 +
      (c.loc (c.coord u).1).p (integerIn k n) at hsnd
  have hy := (c.loc (c.coord b).1).small_period (c.loc (c.coord u).1)
    (c.coord b).2 (c.coord u).2 (c.coord v).2 n hsnd hu1.1 hu1.2 hv1.2
  have hcoord : c.coord v = c.coord u := Prod.ext hfst hy
  have h := congrArg c.coord.symm hcoord
  rw [c.coord.left_inv hv0, c.coord.left_inv hu0] at h
  exact h.symm

/-- A quotient chart is the inverse of the orbit map on a sheet in a
bundle chart. Both its domain and its coordinate image are open. -/
def IsPeriodChart (e : OpenPartialHomeomorph (OrbitSpace A) (E × D k)) : Prop :=
  e.target ⊆ c.coord.target ∧
  ∀ z ∈ e.target, e.symm z = orbitMap A (c.coord.symm z)

/-- The last two assertions express the change of lifts back in the same
bundle trivialization. This implements the canonical identification of
vertical tangent vectors with elements of the vector space fiber. -/
def LiftChange (d : Frame E A)
    (e f : OpenPartialHomeomorph (OrbitSpace A) (E × D k)) (z : E × D k) : Prop :=
  DifferentiableAt ℂ (fun w => f (e.symm w)) z ∧
  (∃ n : ZVec k, ∀ᶠ w in 𝓝 z,
    c.coord (d.coord.symm (f (e.symm w))) = c.slide n w) ∧
  HasFDerivAt (fun v : D k => (c.coord (d.coord.symm (f (e.symm (z.1, v))))).2)
    (ContinuousLinearMap.id ℂ (D k)) z.2

theorem lift_change (d : Frame E A)
    (htrans : ∀ w ∈ c.coord.target, c.coord.symm w ∈ d.coord.source →
      DifferentiableAt ℂ (fun t => d.coord (c.coord.symm t)) w)
    {e f : OpenPartialHomeomorph (OrbitSpace A) (E × D k)}
    (he : c.IsPeriodChart e) (hf : d.IsPeriodChart f)
    {z : E × D k} (hz : z ∈ e.target) (hfz : e.symm z ∈ f.source) :
    c.LiftChange d e f z := by
  let y := f (e.symm z)
  have hy : y ∈ f.target := f.map_source hfz
  have hc : z ∈ c.coord.target := he.1 hz
  have hd : y ∈ d.coord.target := hf.1 hy
  have hq : orbitMap A (c.coord.symm z) = orbitMap A (d.coord.symm y) :=
    (he.2 z hz).symm.trans ((f.left_inv hfz).symm.trans (hf.2 y hy))
  obtain ⟨hb, n, hn⟩ := c.same_orbit (c.coord.map_target hc) hq
  rw [c.coord.right_inv hc] at hn
  have hm : c.slide n z ∈ c.coord.target := by
    rw [← hn]
    exact c.coord.map_source hb
  have hw : c.coord.symm (c.slide n z) = d.coord.symm y := by
    rw [← hn, c.coord.left_inv hb]
  have hd' : c.coord.symm (c.slide n z) ∈ d.coord.source := by
    rw [hw]
    exact d.coord.map_target hd
  let g : E × D k → Point S k := fun t => c.coord.symm (c.slide n t)
  let T : E × D k → E × D k := fun t => d.coord (g t)
  have hT : DifferentiableAt ℂ T z :=
    (htrans _ hm hd').comp z (c.slide_diff n hc)
  have hg : ContinuousAt g z :=
    (c.coord.symm.continuousAt hm).comp (c.slide_diff n hc).continuousAt
  have ht : T z ∈ f.target := by
    change d.coord (c.coord.symm (c.slide n z)) ∈ f.target
    rw [hw, d.coord.right_inv hd]
    exact hy
  have hnear : ∀ᶠ t in 𝓝 z, f (e.symm t) = T t ∧
      c.coord (d.coord.symm (f (e.symm t))) = c.slide n t := by
    filter_upwards [e.open_target.mem_nhds hz,
      hT.continuousAt.eventually_mem (f.open_target.mem_nhds ht),
      hg.eventually_mem (d.coord.open_source.mem_nhds hd'),
      (c.slide_diff n hc).continuousAt.eventually_mem (c.coord.open_target.mem_nhds hm)]
      with t ht0 ht1 ht2 ht3
    have hinv : d.coord.symm (T t) = g t := d.coord.left_inv ht2
    have hEq : f.symm (T t) = e.symm t := by
      rw [hf.2 (T t) ht1, he.2 t ht0, hinv]
      exact c.orbit_slide_target n (he.1 ht0)
    have hval : f (e.symm t) = T t := by rw [← hEq, f.right_inv ht1]
    refine ⟨hval, ?_⟩
    rw [hval, hinv]
    exact c.coord.right_inv ht3
  have hslide : ∀ᶠ t in 𝓝 z,
      c.coord (d.coord.symm (f (e.symm t))) = c.slide n t := by
    filter_upwards [hnear] with t h
    exact h.2
  refine ⟨?_, ⟨n, hslide⟩, ?_⟩
  · apply hT.congr_of_eventuallyEq
    filter_upwards [hnear] with t h
    exact h.1
  · have hid : HasFDerivAt (fun v : D k => v) (ContinuousLinearMap.id ℂ (D k)) z.2 := by
      apply hasFDerivAt_id
    have hv : HasFDerivAt (fun v : D k => (c.slide n (z.1, v)).2)
        (ContinuousLinearMap.id ℂ (D k)) z.2 :=
      hid.add_const ((c.loc z.1).p (integerIn k n))
    apply hv.congr_of_eventuallyEq
    have hcst : Continuous (fun v : D k => (z.1, v)) := continuous_const.prodMk continuous_id
    have hcomp : Tendsto (fun v : D k => (z.1, v)) (𝓝 z.2) (𝓝 z) := hcst.continuousAt
    filter_upwards [hcomp.eventually hslide] with v h
    exact congrArg Prod.snd h

end Frame

/-- Restrict a continuous open map to an open set on which it is injective.
The inverse is chosen on the image, where injectivity determines it. -/
theorem open_sheet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X → Y) (hc : Continuous p) (ho : IsOpenMap p)
    {U : Set X} (hu : IsOpen U) (hinj : InjOn p U) {x : X} (hx : x ∈ U) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ p = (e : X → Y) := by
  classical
  have hex (y : Y) : ∃ z : X, y ∈ p '' U → z ∈ U ∧ p z = y := by
    by_cases hy : y ∈ p '' U
    · obtain ⟨z, hz, h⟩ := hy
      exact ⟨z, fun _ => ⟨hz, h⟩⟩
    · exact ⟨x, fun h => False.elim (hy h)⟩
  let g : Y → X := fun y => (hex y).choose
  have hg (y : Y) (hy : y ∈ p '' U) : g y ∈ U ∧ p (g y) = y :=
    (hex y).choose_spec hy
  have hl (z : X) (hz : z ∈ U) : g (p z) = z := by
    have h := hg (p z) ⟨z, hz, rfl⟩
    exact hinj h.1 hz h.2
  have hgc : ContinuousOn g (p '' U) := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    change Tendsto g (𝓝 y) (𝓝 (g y))
    rw [Filter.tendsto_def]
    intro V hV
    obtain ⟨W, hWV, hW, hgy⟩ := mem_nhds_iff.mp hV
    have hy' : y ∈ p '' (U ∩ W) := ⟨g y, ⟨(hg y hy).1, hgy⟩, (hg y hy).2⟩
    refine Filter.mem_of_superset ((ho _ (hu.inter hW)).mem_nhds hy') ?_
    rintro _ ⟨z, hz, rfl⟩
    change g (p z) ∈ V
    rw [hl z hz.1]
    exact hWV hz.2
  let e : OpenPartialHomeomorph X Y :=
    { toFun := p
      invFun := g
      source := U
      target := p '' U
      map_source' := by
        intro z hz
        exact ⟨z, hz, rfl⟩
      map_target' := by
        intro y hy
        exact (hg y hy).1
      left_inv' := by
        intro z hz
        exact hl z hz
      right_inv' := by
        intro y hy
        exact (hg y hy).2
      open_source := hu
      open_target := ho _ hu
      continuousOn_toFun := hc.continuousOn
      continuousOn_invFun := hgc }
  exact ⟨e, hx, rfl⟩

namespace Variation

variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)

/-- Saturations of open sets are open. Near any two equivalent lifts the
same integral vector supplies a continuous local translation. -/
theorem orbit_open : IsOpenMap (orbitMap V.fiber) := by
  intro U hU
  change IsOpen ((orbitMap V.fiber) ⁻¹' (orbitMap V.fiber '' U))
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  change orbitMap V.fiber b ∈ orbitMap V.fiber '' U at hb
  obtain ⟨a, ha, he⟩ := hb
  obtain ⟨i, hi⟩ := V.cover b.base
  let c := V.ch i
  have hb0 : b ∈ c.coord.source := (c.source_iff b).mpr hi
  obtain ⟨ha0, n, hn⟩ := c.same_orbit hb0 he.symm
  let g : Point S k → Point S k := fun z => c.coord.symm (c.slide n (c.coord z))
  have ht : c.slide n (c.coord b) ∈ c.coord.target := by
    rw [← hn]
    exact c.coord.map_source ha0
  have hstep := (c.coord.symm.continuousAt ht).comp
    (c.slide_diff n (c.coord.map_source hb0)).continuousAt
  have hg' := hstep.comp (c.coord.continuousAt hb0)
  have hg : ContinuousAt g b := hg'
  have hgb : g b = a := by
    change c.coord.symm (c.slide n (c.coord b)) = a
    rw [← hn, c.coord.left_inv ha0]
  have hgbU : g b ∈ U := by
    rw [hgb]
    exact ha
  filter_upwards [c.coord.open_source.mem_nhds hb0, hg.eventually_mem (hU.mem_nhds hgbU)]
    with z hz hzU
  exact ⟨g z, hzU, c.orbit_slide n hz⟩

theorem orbit_local : IsLocalHomeomorph (orbitMap V.fiber) := by
  have hc : Continuous (orbitMap V.fiber) := by
    apply continuous_def.mpr
    intro U hU
    exact hU
  intro b
  obtain ⟨i, hi⟩ := V.cover b.base
  have hb := ((V.ch i).source_iff b).mpr hi
  obtain ⟨U, hmem, hopen, hinj⟩ := (V.ch i).local_injective hb
  exact open_sheet (orbitMap V.fiber) hc V.orbit_open hopen hinj hmem

/-- Each specified lift has a quotient chart in which the orbit map is
literally the original bundle coordinate map on a neighborhood. Thus the
local map and its inverse have identity coordinate expressions. -/
theorem chart_at_lift (i : I) (a : Point S k) (ha : a ∈ (V.ch i).coord.source) :
    ∃ e : OpenPartialHomeomorph (OrbitSpace V.fiber) (E × D k),
      (V.ch i).IsPeriodChart e ∧ orbitMap V.fiber a ∈ e.source ∧
      e (orbitMap V.fiber a) = (V.ch i).coord a ∧
      ∀ᶠ b in 𝓝 a, orbitMap V.fiber b ∈ e.source ∧
        e (orbitMap V.fiber b) = (V.ch i).coord b := by
  let c := V.ch i
  obtain ⟨u, hu, hq⟩ := V.orbit_local a
  let e := u.symm.trans c.coord
  have hval (b : Point S k) (hb : b ∈ u.source) (hc : b ∈ c.coord.source) :
      orbitMap V.fiber b ∈ e.source ∧ e (orbitMap V.fiber b) = c.coord b := by
    have ht : orbitMap V.fiber b ∈ u.target := by
      rw [hq]
      exact u.map_source hb
    have hleft : u.symm (orbitMap V.fiber b) = b := by
      rw [hq]
      exact u.left_inv hb
    have hs : u.symm (orbitMap V.fiber b) ∈ c.coord.source := by
      rw [hleft]
      exact hc
    refine ⟨⟨ht, hs⟩, ?_⟩
    change c.coord (u.symm (orbitMap V.fiber b)) = c.coord b
    rw [hleft]
  have he : c.IsPeriodChart e := by
    constructor
    · intro z hz
      exact hz.1
    · intro z _
      exact (congrFun hq (c.coord.symm z)).symm
  refine ⟨e, he, (hval a hu ha).1, (hval a hu ha).2, ?_⟩
  filter_upwards [u.open_source.mem_nhds hu, c.coord.open_source.mem_nhds ha]
    with b hb hc
  exact hval b hb hc

theorem cover_orbit (y : OrbitSpace V.fiber) :
    ∃ e : OpenPartialHomeomorph (OrbitSpace V.fiber) (E × D k),
      y ∈ e.source ∧ ∃ i, (V.ch i).IsPeriodChart e := by
  obtain ⟨a, rfl⟩ := orbit_onto V.fiber y
  obtain ⟨i, hi⟩ := V.cover a.base
  obtain ⟨e, he, ha, _⟩ := V.chart_at_lift i a (((V.ch i).source_iff a).mpr hi)
  exact ⟨e, ha, i, he⟩

/-- The charted space on the actual orbit space with its quotient topology. -/
abbrev periodChartedSpace : ChartedSpace (E × D k) (OrbitSpace V.fiber) :=
  { atlas := {e | ∃ i, (V.ch i).IsPeriodChart e}
    chartAt y := (V.cover_orbit y).choose
    mem_chart_source y := (V.cover_orbit y).choose_spec.1
    chart_mem_atlas y := (V.cover_orbit y).choose_spec.2 }

end Variation

end PeriodCharts

open PeriodCharts

/-- Polarization coordinates and holomorphic period charts in the
rank-one argument of Theorem 6.32. The local formulas for L include its
holomorphic inverse and the projected real frames for every local flat
integral basis. The quotient charts cover every orbit, work at every lift,
and have holomorphic changes whose relative differentials are the identity
in the original fiber. -/
theorem polarizedPeriodCharts {S E I : Type*} {k : ℕ}
    [TopologicalSpace S] [TopologicalSpace (Point S k)]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k) :
    (∃ L : S → (D k ≃ₗ[ℂ] Cov k),
      (∀ s v u, L s ((V.fiber s).p v) u = (V.fiber s).q v ((V.fiber s).j u)) ∧
      ∀ i, ∃ l : E → (D k ≃ₗ[ℂ] Cov k),
        (V.ch i).IsPolar L l ∧ (V.ch i).IntegralFrames l) ∧
    Function.Surjective (orbitMap V.fiber) ∧
    IsLocalHomeomorph (orbitMap V.fiber) ∧
    (∀ y : OrbitSpace V.fiber,
      ∃ e : OpenPartialHomeomorph (OrbitSpace V.fiber) (E × D k),
        y ∈ e.source ∧ ∃ i, (V.ch i).IsPeriodChart e) ∧
    (∀ i (a : Point S k), a ∈ (V.ch i).coord.source →
      ∃ e : OpenPartialHomeomorph (OrbitSpace V.fiber) (E × D k),
        (V.ch i).IsPeriodChart e ∧ orbitMap V.fiber a ∈ e.source ∧
        e (orbitMap V.fiber a) = (V.ch i).coord a ∧
        ∀ᶠ b in 𝓝 a, orbitMap V.fiber b ∈ e.source ∧
          e (orbitMap V.fiber b) = (V.ch i).coord b) ∧
    ∀ i j (e f : OpenPartialHomeomorph (OrbitSpace V.fiber) (E × D k)),
      (V.ch i).IsPeriodChart e → (V.ch j).IsPeriodChart f →
      ∀ z ∈ e.target, e.symm z ∈ f.source → (V.ch i).LiftChange (V.ch j) e f z := by
  refine ⟨?_, orbit_onto V.fiber, V.orbit_local, V.cover_orbit, V.chart_at_lift, ?_⟩
  · refine ⟨fun s => (V.fiber s).polar, ?_, ?_⟩
    · exact fun s v u => (V.fiber s).polar_p v u
    · intro i
      exact ⟨fun x => ((V.ch i).loc x).polar,
        (V.ch i).isPolar, (V.ch i).integral_frames⟩
  · intro i j e f he hf z hz hfz
    exact (V.ch i).lift_change (V.ch j) (V.bHol i j) he hf hz hfz

end NzLean.VariationNonabelianHodgeStructure

end
