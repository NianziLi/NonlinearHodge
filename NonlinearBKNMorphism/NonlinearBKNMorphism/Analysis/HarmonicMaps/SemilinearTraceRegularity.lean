import NonlinearBKNMorphism.Analysis.HarmonicMaps.InteriorJetCompactness

/-! Interior smoothness and identification of the limiting trace. This proves
the elliptic regularity step for the harmonic-map equation in coordinates.
Rotated difference quotients give a direct bootstrap. A quadratic touching
function identifies the resulting classical trace. -/

set_option maxHeartbeats 2700000

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.EllipticLimit
open LocalCompactness

abbrev JetSpace (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E × F × (E →L[ℝ] F)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]

def phase (f : E → F) (x : E) : JetSpace E F := (x,f x,fderiv ℝ f x)

structure Equation (U : Set E) (V : E → ι → E) (A : ℕ → E → ι → E)
    (f : E → F) (u : ℕ → E → F) (H : JetSpace E F → F) : Prop where
  opened : IsOpen U
  frame : MovingFrames U V A
  maps : SmoothPaths U u f
  first : ∀ x ∈ U, DifferentiableAt ℝ f x ∧ ContinuousAt (fderiv ℝ f) x
  derivatives : ∀ x ∈ U, ∀ (s : ℕ → ℕ) (z : ℕ → E), Tendsto s atTop atTop →
    Tendsto z atTop (𝓝 x) → Tendsto (fun k => fderiv ℝ (u (s k)) (z k)) atTop (𝓝 (fderiv ℝ f x))
  rhs : ∀ x ∈ U, ContDiffAt ℝ ∞ H (phase f x)
  traces : ∀ x ∈ U, ∀ (s : ℕ → ℕ) (z : ℕ → E), Tendsto s atTop atTop →
    Tendsto z atTop (𝓝 x) → Tendsto (fun k => secondTrace (A (s k) (z k)) (u (s k)) (z k))
      atTop (𝓝 (H (phase f x)))

def Precise (U : Set E) (V : E → ι → E) (A : ℕ → E → ι → E)
    (f : E → F) (u : ℕ → E → F) (H : JetSpace E F → F) : Prop :=
  (∀ n, Fits (A n) V U n) ∧ ∀ n, ∀ x ∈ U,
    ‖u n x - f x‖ ≤ spacing n ^ 2 ∧
    ‖fderiv ℝ (u n) x - fderiv ℝ f x‖ ≤ spacing n ^ 2 ∧
    ‖secondTrace (A n x) (u n) x - H (phase f x)‖ ≤ spacing n ^ 2

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {U : Set E} {V : E → ι → E} {A : ℕ → E → ι → E}
  {f : E → F} {u : ℕ → E → F} {H : JetSpace E F → F}

theorem Equation.phase_cont (S : Equation U V A f u H) {x : E} (hx : x ∈ U) :
    ContinuousAt (phase f) x :=
  continuousAt_id.prodMk ((S.first _ hx).1.continuousAt.prodMk (S.first _ hx).2)

private theorem Equation.first_near (S : Equation U V A f u H) {x : E} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  filter_upwards [S.opened.mem_nhds hx] with y hy
  exact (S.first y hy).1

theorem Equation.thin (S : Equation U V A f u H) {x : E} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∃ (B : ℕ → E → ι → E) (v : ℕ → E → F),
      Equation (ball x R) V B f v H ∧ Precise (ball x R) V B f v H := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨R,hR,hK⟩ := innerBall S.opened hx
  let K := closedBall x R
  have hc : IsCompact K := isCompact_closedBall _ _
  have good (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ Fits (A n) V K k ∧ ∀ y ∈ K,
      ‖u n y - f y‖ ≤ spacing k ^ 2 ∧
      ‖fderiv ℝ (u n) y - fderiv ℝ f y‖ ≤ spacing k ^ 2 ∧
      ‖secondTrace (A n y) (u n) y - H (phase f y)‖ ≤ spacing k ^ 2 := by
    refine ((eventually_ge_atTop k).and ((S.frame.fitsEventually S.opened hc hK k).and ?_)).exists
    apply onCompact hc
    intro a ha s z hs hz
    have hy := hK ha
    have h₁ := (S.maps.paths _ hy s z hs hz).2.sub ((S.first _ hy).1.continuousAt.tendsto.comp hz)
    have h₂ := (S.derivatives _ hy s z hs hz).sub ((S.first _ hy).2.tendsto.comp hz)
    have h₃ := (S.traces _ hy s z hs hz).sub
      ((S.rhs _ hy).continuousAt.tendsto.comp ((S.phase_cont hy).tendsto.comp hz))
    rw [sub_self] at h₁ h₂ h₃
    have hp := pow_pos (spacing_pos k) 2
    filter_upwards [Metric.tendsto_nhds.mp h₁ _ hp,Metric.tendsto_nhds.mp h₂ _ hp,
      Metric.tendsto_nhds.mp h₃ _ hp] with j hj hj' hj''
    simp only [dist_zero_right,Function.comp_def] at hj hj' hj''
    exact ⟨le_of_lt hj,le_of_lt hj',le_of_lt hj''⟩
  choose s hs hfit hv using good
  have ht := indices hs
  have sub : ball x R ⊆ U := ball_subset_closedBall.trans hK
  refine ⟨R,hR,fun k => A (s k),fun k => u (s k),?_,?_,?_⟩
  · refine ⟨isOpen_ball,S.frame.restrict sub ht,⟨?_⟩,fun y hy => S.first y (sub hy),?_,
      fun y hy => S.rhs y (sub hy),?_⟩
    · intro y hy r z hr hz
      exact S.maps.paths y (sub hy) (s ∘ r) z (ht.comp hr) hz
    · intro y hy r z hr hz
      exact S.derivatives y (sub hy) (s ∘ r) z (ht.comp hr) hz
    · intro y hy r z hr hz
      exact S.traces y (sub hy) (s ∘ r) z (ht.comp hr) hz
  · exact fun k y hy => hfit k y (ball_subset_closedBall hy)
  · exact fun k y hy => hv k y (ball_subset_closedBall hy)

def increment (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (t : ℝ) :
    F × F →L[ℝ] F × F :=
  (ContinuousLinearMap.fst ℝ F F).prod
    (t⁻¹ • (ContinuousLinearMap.snd ℝ F F - ContinuousLinearMap.fst ℝ F F))

def prolong (f : E → F) (z : TangentModel E) : F × F :=
  (f (foot E z),fderiv ℝ f (foot E z) (vertical E z))

def increments (u : ℕ → E → F) (n : ℕ) (z : TangentModel E) : F × F :=
  increment F (spacing n) (u n (foot E z),u n (displaced E (spacing n) z))

def readDerivative (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : F × F →L[ℝ] F) :
    (TangentModel E →L[ℝ] F × F) →L[ℝ] (E →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ E (F × F) F P).comp
    ((ContinuousLinearMap.compL ℝ E (TangentModel E) (F × F)).flip (horizontal E))

def basePhase (p : JetSpace (TangentModel E) (F × F)) : JetSpace E F :=
  (foot E p.1,p.2.1.1,readDerivative E (ContinuousLinearMap.fst ℝ F F) p.2.2)

def variationPhase (p : JetSpace (TangentModel E) (F × F)) : JetSpace E F :=
  (vertical E p.1,p.2.1.2,readDerivative E (ContinuousLinearMap.snd ℝ F F) p.2.2)

def differentiateRhs (H : JetSpace E F → F) (p : JetSpace (TangentModel E) (F × F)) : F × F :=
  (H (basePhase p),fderiv ℝ H (basePhase p) (variationPhase p))

private theorem basePhase_eq {z : TangentModel E} (hf : DifferentiableAt ℝ f (foot E z))
    (hg : DifferentiableAt ℝ (prolong f) z) : basePhase (phase (prolong f) z) = phase f (foot E z) := by
  let P := ContinuousLinearMap.fst ℝ F F
  have he : P.comp (fderiv ℝ (prolong f) z) = (fderiv ℝ f (foot E z)).comp (foot E) :=
    (P.hasFDerivAt.comp z hg.hasFDerivAt).fderiv.symm.trans
      (hf.hasFDerivAt.comp z (foot E).hasFDerivAt).fderiv
  have hi : readDerivative E P (fderiv ℝ (prolong f) z) = fderiv ℝ f (foot E z) := by
    ext v
    change (P.comp (fderiv ℝ (prolong f) z)) (horizontal E v) = _
    rw [he,ContinuousLinearMap.comp_apply,foot_horizontal]
  exact congrArg (fun L => (foot E z,f (foot E z),L)) hi

private theorem incrementPaths (S : Equation U V A f u H) (C : Precise U V A f u H) :
    SmoothPaths ((foot E) ⁻¹' U) (increments u) (prolong f) := by
  constructor
  intro x hx s z hs hz
  let p := fun k => foot E (z k)
  let q := fun k => displaced E (spacing (s k)) (z k)
  have hp : Tendsto p atTop (𝓝 (foot E x)) := ((foot E).continuous.tendsto _).comp hz
  have hq : Tendsto q atTop (𝓝 (foot E x)) := displacedPath hs hz
  have a := S.maps.paths _ hx s p hs hp
  have b := S.maps.paths _ hx s q hs hq
  refine ⟨?_,?_⟩
  · filter_upwards [a.1,b.1] with k hk hk'
    exact pairSmooth (spacing (s k)) (increment F (spacing (s k)))
      (f := u (s k)) (g := u (s k)) (x := z k) hk hk'
  · have he (w : ℕ → E) (hw : Tendsto w atTop (𝓝 (foot E x))) :
        Tendsto (fun k => (spacing (s k))⁻¹ • (u (s k) (w k) - f (w k))) atTop (𝓝 0) := by
      apply negligible (spacing_lim.comp hs) (fun k => spacing_pos (s k))
      exact (hw.eventually (S.opened.mem_nhds hx)).mono fun k hk => (C.2 (s k) _ hk).1
    have hd := S.first_near (x := foot E x) hx
    have h := secantLimit hd (S.first _ hx).2 hs hz
    exact a.2.prodMk_nhds (perturbOne (he p hp) (he q hq) h)

/-- The differentiated trace equation, including a normalization of the
unknown derivative. This is used both for the a priori estimate and after
the first derivatives have been identified. -/
private theorem incrementTrace (S : Equation U V A f u H) (C : Precise U V A f u H)
    {x : TangentModel E} (hx : foot E x ∈ U) {s : ℕ → ℕ} {z : ℕ → TangentModel E}
    (hs : Tendsto s atTop atTop) (hz : Tendsto z atTop (𝓝 x))
    {r : ℕ → ℝ} {c : ℝ} {L : TangentModel E →L[ℝ] F × F} (hr : Tendsto r atTop (𝓝 c))
    (hl : Tendsto (fun k => r k • fderiv ℝ (increments u (s k)) (z k)) atTop (𝓝 L)) :
    Tendsto (fun k => r k • secondTrace (mixed A A (s k) (z k)) (increments u (s k)) (z k))
      atTop (𝓝 (c • H (phase f (foot E x)),fderiv ℝ H (phase f (foot E x))
        (c • vertical E x,c • fderiv ℝ f (foot E x) (vertical E x),
          readDerivative E (ContinuousLinearMap.snd ℝ F F) L))) := by
  let p := fun k => foot E (z k)
  let q := fun k => displaced E (spacing (s k)) (z k)
  let t := fun k => spacing (s k)
  let P := readDerivative E (ContinuousLinearMap.snd ℝ F F)
  have hp : Tendsto p atTop (𝓝 (foot E x)) := ((foot E).continuous.tendsto _).comp hz
  have hq : Tendsto q atTop (𝓝 (foot E x)) := displacedPath hs hz
  have ht : Tendsto t atTop (𝓝 0) := spacing_lim.comp hs
  have ht' (k : ℕ) : 0 < t k := spacing_pos _
  have a := S.maps.paths _ hx s p hs hp
  have b := S.maps.paths _ hx s q hs hq
  have err (w : ℕ → E) (hw : Tendsto w atTop (𝓝 (foot E x))) :
      Tendsto (fun k => (t k)⁻¹ • (fderiv ℝ (u (s k)) (w k) - fderiv ℝ f (w k))) atTop (𝓝 0) ∧
      Tendsto (fun k => (t k)⁻¹ • (secondTrace (A (s k) (w k)) (u (s k)) (w k) - H (phase f (w k))))
        atTop (𝓝 0) := by
    have hh := hw.eventually (S.opened.mem_nhds hx)
    exact ⟨negligible ht ht' (hh.mono fun k hk => (C.2 (s k) _ hk).2.1),
      negligible ht ht' (hh.mono fun k hk => (C.2 (s k) _ hk).2.2)⟩
  have ep := err p hp
  have eq := err q hq
  have hdu : Tendsto (fun k => (r k * (t k)⁻¹) •
      (fderiv ℝ (u (s k)) (q k) - fderiv ℝ (u (s k)) (p k))) atTop (𝓝 (P L)) := by
    refine ((P.continuous.tendsto _).comp hl).congr' ?_
    filter_upwards [a.1,b.1] with k hk hk'
    have he : P (fderiv ℝ (increments u (s k)) (z k)) =
        (t k)⁻¹ • (fderiv ℝ (u (s k)) (q k) - fderiv ℝ (u (s k)) (p k)) := by
      ext v
      exact congrArg Prod.snd (pairDerivative (spacing (s k)) (increment F (spacing (s k)))
        (f := u (s k)) (g := u (s k)) (x := z k) hk hk' v)
    change P (r k • fderiv ℝ (increments u (s k)) (z k)) = _
    rw [map_smul,he,smul_smul]
  have hd := perturb (flipError ep.1) (flipError eq.1) hr hdu
  have hdf := S.first_near (x := foot E x) hx
  have hv := hr.smul (secantLimit hdf (S.first _ hx).2 hs hz)
  have hm := hr.smul (displacedRate (s := s) hz)
  simp only [smul_smul] at hv hm
  have hj : Tendsto (fun k => (r k * (t k)⁻¹) • (phase f (q k) - phase f (p k))) atTop
      (𝓝 (c • vertical E x,c • fderiv ℝ f (foot E x) (vertical E x),P L)) :=
    hm.prodMk_nhds (hv.prodMk_nhds hd)
  have rh := S.rhs _ hx
  have hsec := scaleChain (nearDiff (rh.of_le (by norm_num))) (smoothD rh).continuousAt
    ((S.phase_cont hx).tendsto.comp hp) ((S.phase_cont hx).tendsto.comp hq) hj
  have hfinal := perturb ep.2 eq.2 hr hsec
  refine ((hr.smul (S.traces _ hx s p hs hp)).prodMk_nhds hfinal).congr' ?_
  filter_upwards [a.1,b.1] with k hk hk'
  have htr := pairTrace A A (s k) (increment F (spacing (s k)))
    (f := u (s k)) (g := u (s k)) (x := z k) hk hk'
  refine Eq.trans ?_ (congrArg (fun v : F × F => r k • v) htr.symm)
  apply Prod.ext
  · rfl
  · exact mul_smul (r k) (t k)⁻¹
      (secondTrace (A (s k) (q k)) (u (s k)) (q k) -
        secondTrace (A (s k) (p k)) (u (s k)) (p k))

/-- One bootstrap step. The equation on the tangent model is again a
semilinear equation with smooth dependence on the first jet. -/
theorem Equation.lift (S : Equation U V A f u H) (C : Precise U V A f u H) :
    Equation ((foot E) ⁻¹' U) (liftedFrame V) (mixed A A) (prolong f) (increments u)
      (differentiateRhs H) := by
  let W := (foot E) ⁻¹' U
  have hw : IsOpen W := S.opened.preimage (foot E).continuous
  have frame := pairedFrames S.opened S.frame S.frame C.1 C.1
  have maps := incrementPaths S C
  have control (x : TangentModel E) (hx : x ∈ W) : TraceControl (mixed A A) (increments u) x := by
    intro s z hs hz r c L hr hl
    exact ⟨_,incrementTrace S C hx hs hz hr hl⟩
  have jets (x : TangentModel E) (hx : x ∈ W) : MovingJet (increments u) x (prolong f x) :=
    derivativeTrack hw frame maps hx (control x hx)
  have hbase (x : TangentModel E) (hx : x ∈ W) :
      basePhase (phase (prolong f) x) = phase f (foot E x) :=
    basePhase_eq (S.first _ hx).1 (identifyJet hw jets hx).1
  refine ⟨hw,frame,maps,fun x hx => ⟨(identifyJet hw jets hx).1,continuousJet hw jets hx⟩,
    fun x hx s z hs hz => ((identifyJet hw jets hx).2 s z hs hz).slopes,?_,?_⟩
  · intro x hx
    let p := phase (prolong f) x
    have h₁ : ContDiffAt ℝ ∞ (basePhase (E := E) (F := F)) p := by
      unfold basePhase
      fun_prop
    have h₂ : ContDiffAt ℝ ∞ (variationPhase (E := E) (F := F)) p := by
      unfold variationPhase
      fun_prop
    have h₃ : ContDiffAt ℝ ∞ H (basePhase p) := by
      rw [show basePhase p = _ from hbase x hx]
      exact S.rhs _ hx
    exact (h₃.comp p h₁).prodMk (((smoothD h₃).comp p h₁).clm_apply h₂)
  · intro x hx s z hs hz
    have hd := ((identifyJet hw jets hx).2 s z hs hz).slopes
    have hl := incrementTrace S C hx hs hz (tendsto_const_nhds (x := (1 : ℝ)))
      (L := fderiv ℝ (prolong f) x) (by simpa only [one_smul] using hd)
    unfold differentiateRhs
    rw [hbase x hx]
    simpa only [one_smul,variationPhase,phase,prolong] using hl

private theorem directions {m : ℕ} {x : E}
    (h : ∀ v : E, ContDiffAt ℝ m (fun y => fderiv ℝ f y v) x) :
    ContDiffAt ℝ m (fderiv ℝ f) x := by
  let b := Module.finBasis ℝ E
  let T : (Fin (Module.finrank ℝ E) → F) →ₗ[ℝ] (E →L[ℝ] F) :=
    { toFun := fun v => (b.constr ℝ v).toContinuousLinearMap
      map_add' := by
        intro v w
        ext y
        exact DFunLike.congr_fun (map_add (b.constr ℝ) v w) y
      map_smul' := by
        intro c v
        ext y
        exact DFunLike.congr_fun (map_smul (b.constr ℝ) c v) y }
  have he (L : E →L[ℝ] F) : T (fun i => L (b i)) = L := by
    have hh : b.constr ℝ (fun i => L (b i)) = L.toLinearMap := by
      apply b.ext
      intro i
      simp
    ext y
    exact DFunLike.congr_fun hh y
  let w := fun y i => fderiv ℝ f y (b i)
  have hw : ContDiffAt ℝ m w x := contDiffAt_pi.mpr fun i => h (b i)
  have ht := T.toContinuousLinearMap.contDiff.contDiffAt.comp x hw
  have he' : T.toContinuousLinearMap ∘ w = fderiv ℝ f := funext fun y => he _
  rw [he'] at ht
  exact ht

universe u₁ u₂ u₃

private theorem allOrders (m : ℕ) :
    ∀ {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {F : Type u₂} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {ι : Type u₃} [Fintype ι] {U : Set E} {V : E → ι → E} {A : ℕ → E → ι → E}
      {f : E → F} {u : ℕ → E → F} {H : JetSpace E F → F},
      Equation U V A f u H → ∀ x ∈ U, ContDiffAt ℝ m f x := by
  induction m with
  | zero =>
    intro E _ _ _ F _ _ _ ι _ U V A f u H S x hx
    have hc : ContDiffOn ℝ 0 f U := contDiffOn_zero.mpr fun y hy =>
      (S.first y hy).1.continuousAt.continuousWithinAt
    simpa only [Nat.cast_zero] using hc.contDiffAt (S.opened.mem_nhds hx)
  | succ m ih =>
    intro E _ _ _ F _ _ _ ι _ U V A f u H S x hx
    obtain ⟨R,hR,B,v,T,C⟩ := S.thin hx
    have Q := T.lift C
    have hh : ContDiffAt ℝ m (fderiv ℝ f) x := by
      apply directions
      intro w
      have hi : joinPoint E (x,w) ∈ (foot E) ⁻¹' ball x R := by
        change foot E (joinPoint E (x,w)) ∈ ball x R
        rw [foot_join]
        exact mem_ball_self hR
      have h := ih Q _ hi
      have hj : ContDiffAt ℝ m (fun y : E => joinPoint E (y,w)) x :=
        (joinPoint E).contDiff.contDiffAt.comp x (contDiffAt_id.prodMk contDiffAt_const)
      have ht := (ContinuousLinearMap.snd ℝ F F).contDiff.contDiffAt.comp x (h.comp x hj)
      change ContDiffAt ℝ m (fun y => fderiv ℝ f (foot E (joinPoint E (y,w)))
        (vertical E (joinPoint E (y,w)))) x at ht
      simpa only [foot_join,vertical_join] using ht
    have hnext := (contDiffAt_succ_iff_hasFDerivAt
      (𝕜 := ℝ) (n := m) (f := f) (x := x)).mpr
      ⟨fderiv ℝ f, ⟨U, S.opened.mem_nhds hx,
        fun y hy => (S.first y hy).1.hasFDerivAt⟩, hh⟩
    simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one] using hnext

theorem Equation.smooth (S : Equation U V A f u H) {x : E} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ f x := by
  exact contDiffAt_infty.mpr fun m => allOrders m S x hx

/-- A quadratic touching test identifies the classical trace after the
bootstrap. It requires only convergence of the traces of the approximants. -/
theorem semilinear_regular (S : Equation U V A f u H) {a : E} (ha : a ∈ U) :
    ContDiffAt ℝ ∞ f a ∧ secondTrace (V a) f a = H (phase f a) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  refine ⟨S.smooth ha,?_⟩
  by_contra bad
  let d := secondTrace (V a) f a - H (phase f a)
  have hd : d ≠ 0 := sub_ne_zero.mpr bad
  obtain ⟨L,_,hL⟩ := normWitness d
  let M := ∑ i, ‖V a i‖ ^ 2
  let c := (2*M+1)/‖d‖
  let T : F × F →L[ℝ] ℝ := (c • L).comp
    (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F)
  let p := fun n y => T (u n y,f y)
  have hneg : T (H (phase f a),secondTrace (V a) f a) + 2*M < 0 := by
    change c * L (H (phase f a) - secondTrace (V a) f a) + 2*M < 0
    have he : H (phase f a) - secondTrace (V a) f a = -d := by dsimp only [d]; abel
    rw [he,map_neg,hL,mul_neg,show c * ‖d‖ = 2*M+1 from div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
    linarith
  obtain ⟨R,hR,N,hN⟩ := nearUniform (a := a) (P := fun n y => y ∈ U ∧
    ContDiffAt ℝ 2 (p n) y ∧ secondTrace (A n y) (p n) y + 2 * (∑ i, ‖A n y i‖ ^ 2) < 0) (by
      intro s z hs hz
      have hv (i : ι) := (S.frame.jet S.opened ha i hs hz).values
      have hD := (smoothD (smoothD (S.smooth ha))).continuousAt.tendsto.comp hz
      have hf : Tendsto (fun k => secondTrace (A (s k) (z k)) f (z k)) atTop
          (𝓝 (secondTrace (V a) f a)) := by
        unfold secondTrace
        apply sumLim
        intro i
        exact applyLim (applyLim hD (hv i)) (hv i)
      have hm : Tendsto (fun k => ∑ i, ‖A (s k) (z k) i‖ ^ 2) atTop (𝓝 M) :=
        sumLim fun i => (hv i).norm.pow 2
      have ht := ((T.continuous.tendsto _).comp ((S.traces _ ha s z hs hz).prodMk_nhds hf)).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hm)
      filter_upwards [hz.eventually (S.opened.mem_nhds ha),(S.maps.paths _ ha s z hs hz).1,
        ht.eventually (gt_mem_nhds hneg)] with k hk hk' hk''
      have h₁ : ContDiffAt ℝ 2 f (z k) := (S.smooth hk).of_le (by norm_num)
      refine ⟨hk,T.contDiff.contDiffAt.comp _ (hk'.prodMk h₁),?_⟩
      dsimp only [p]
      rw [tracePair _ T hk' h₁]
      exact hk'')
  have hsmall : ∀ᶠ n in atTop, ∀ y ∈ closedBall a R, |p n y| < R^2/4 := by
    apply onCompact (isCompact_closedBall _ _)
    intro x hx s z hs hz
    have hu := (hN N le_rfl x hx).1
    have h := ((c • L).continuous.tendsto _).comp
      ((S.maps.paths x hu s z hs hz).2.sub ((S.first x hu).1.continuousAt.tendsto.comp hz))
    rw [sub_self,map_zero] at h
    have hp : Tendsto (fun k => p (s k) (z k)) atTop (𝓝 0) := h
    have hh := hp.abs
    rw [abs_zero] at hh
    exact hh.eventually (gt_mem_nhds (by positivity : 0 < R^2/4))
  obtain ⟨n,hn,hb⟩ := ((eventually_ge_atTop N).and hsmall).exists
  let g := fun y => p n y + ‖y-a‖^2
  have hg : ContinuousOn g (closedBall a R) := by
    intro y hy
    exact ((hN n hn y hy).2.1.continuousAt.add
      ((continuousAt_id.sub continuousAt_const).norm.pow 2)).continuousWithinAt
  obtain ⟨y,hy,hmin⟩ := (isCompact_closedBall a R).exists_isMinOn
    ⟨a,mem_closedBall_self hR.le⟩ hg
  have hyi : y ∈ ball a R := by
    have h : g y ≤ g a := hmin (mem_closedBall_self hR.le)
    simp only [g, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    rw [mem_ball,dist_eq_norm]
    have h₁ := (abs_lt.mp (hb y hy)).1
    have h₂ := (abs_lt.mp (hb a (mem_closedBall_self hR.le))).2
    apply lt_of_not_ge
    intro hge
    linarith only [h, h₁, h₂, pow_le_pow_left₀ hR.le hge 2, sq_nonneg R]
  have col (i : ι) : -2 * ‖A n y i‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ (p n)) y (A n y i) (A n y i) := by
    by_cases he : A n y i = 0
    · simp [he]
    let v := A n y i
    let x := a + (R/‖v‖) • v
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr he
    have hx : dist x a = R := by
      rw [dist_eq_norm]
      dsimp only [x]
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < R/‖v‖),
        div_mul_cancel₀ _ hv.ne']
    have hx' : x ∈ closedBall a R := mem_closedBall.mpr hx.le
    have hdxy : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
      intro heq
      have h := mem_ball.mp hyi
      rw [← heq,hx] at h
      exact lt_irrefl _ h))
    have hp : ∀ᶠ t in 𝓝 (0 : ℝ), score (p n) a 0 0 (x+t • (0 : E),y+t • v) ≤
        score (p n) a 0 0 (x,y) := by
      filter_upwards [(line_tendsto y v).eventually (isOpen_ball.mem_nhds hyi)] with t ht
      have h : g y ≤ g (y + t • v) := hmin (ball_subset_closedBall ht)
      dsimp only [g] at h
      simp only [score,smul_zero,add_zero,zero_mul,sub_zero]
      linarith only [h]
    have h := hessian_comparison (hN n hn x hx').2.1 (hN n hn y hy).2.1
      hdxy (show (0 : ℝ) ≤ 0 from le_rfl) 0 hp
    simp only [map_zero,ContinuousLinearMap.zero_apply,zero_div,zero_mul,sub_zero,zero_add] at h
    change -2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (p n)) y v v
    linarith only [h]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => col i)
  rw [← Finset.mul_sum] at hsum
  have hbad := (hN n hn y hy).2.2
  unfold secondTrace at hbad
  linarith only [hsum,hbad]

end ComplexFiberBundle.Analysis.HarmonicMaps.EllipticLimit
end