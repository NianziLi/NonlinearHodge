import ComplexFiberBundle.Geometry.PeriodMaps.RealPeriodComparison

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
namespace RealPeriod

variable {n : ℕ}

open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

open Complex
open scoped ComplexConjugate

def complexCoeff (Y : Type) [TopologicalSpace Y] : Cech.Coeff Y ℂ :=
  fun x =>
    { carrier := {u | ∃ c : ℂ, ∀ᶠ y in 𝓝 x, u y = c}
      zero_mem' := ⟨0,Eventually.of_forall (fun _ => rfl)⟩
      add_mem' := by
        rintro u v ⟨a,ha⟩ ⟨b,hb⟩
        exact ⟨a+b,(ha.and hb).mono fun _ h => congrArg₂ (· + ·) h.1 h.2⟩
      neg_mem' := by
        rintro u ⟨a,ha⟩
        exact ⟨-a,ha.mono fun _ h => congrArg Neg.neg h⟩ }

theorem complexToOx (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y] :
    MapsCoeff (complexCoeff Y) (oxCoeff (Coord n) Y) (AddMonoidHom.id ℂ) := by
  rintro x u ⟨a,ha⟩
  change ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ,ℂ) ⊤ u z
  exact ha.eventually_nhds.mono fun _ h => (contMDiffAt_const (c := a)).congr_of_eventuallyEq h

theorem conjugate (Y : Type) [TopologicalSpace Y] :
    MapsCoeff (complexCoeff Y) (complexCoeff Y) (starRingEnd ℂ).toAddMonoidHom := by
  rintro x u ⟨a,ha⟩
  exact ⟨conj a,ha.mono fun _ h => congrArg (starRingEnd ℂ) h⟩

theorem part (Y : Type) [TopologicalSpace Y] (l : ℂ →+ ℝ) :
    MapsCoeff (complexCoeff Y) (realCoeff Y) l := by
  rintro x u ⟨a,ha⟩
  exact ⟨l a,ha.mono fun _ h => congrArg l h⟩

def complexifyReal (p q : Code (realCoeff Y) ⊤) : Code (complexCoeff Y) ⊤ where
  rep x y := (p.rep x y : ℂ) + (q.rep x y : ℂ) * I
  lift x hx := by
    obtain ⟨u,hu⟩ := p.lift x hx
    obtain ⟨v,hv⟩ := q.lift x hx
    refine ⟨fun y => u y + (v y : ℂ) * I,?_⟩
    filter_upwards [hu,hv] with y hy hy'
    obtain ⟨a,ha⟩ := hy
    obtain ⟨b,hb⟩ := hy'
    refine ⟨(a : ℂ) + (b : ℂ) * I,?_⟩
    filter_upwards [ha,hb] with z hz hz'
    rw [← hz,← hz']
    simp only [Pi.sub_apply,ofReal_sub]
    ring

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem complexify_injective (p q : Code (complexCoeff Y) ⊤)
    (hr : (part Y reCLM.toLinearMap.toAddMonoidHom).mapHOne ⊤ (clQ p) =
          (part Y reCLM.toLinearMap.toAddMonoidHom).mapHOne ⊤ (clQ q))
    (hi : (part Y imCLM.toLinearMap.toAddMonoidHom).mapHOne ⊤ (clQ p) =
          (part Y imCLM.toLinearMap.toAddMonoidHom).mapHOne ⊤ (clQ q)) :
    clQ p = clQ q := by
  rw [MapsCoeff.mapHOne_clQ,MapsCoeff.mapHOne_clQ,eq_classes] at hr hi
  obtain ⟨u,hu⟩ := hr
  obtain ⟨v,hv⟩ := hi
  refine (eq_classes p q).mpr ⟨fun y => (u y : ℂ) + (v y : ℂ) * I,fun x hx => ?_⟩
  obtain ⟨a,ha⟩ := hu x hx
  obtain ⟨b,hb⟩ := hv x hx
  refine ⟨(a : ℂ) + (b : ℂ) * I,?_⟩
  filter_upwards [ha,hb] with y hy hy'
  apply Complex.ext
  · simpa using (show (q.rep x y).re - (p.rep x y).re - u y = a from hy)
  · simpa using (show (q.rep x y).im - (p.rep x y).im - v y = b from hy')

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Splitting a class into real and imaginary parts is bijective already
in the resolution, for arbitrary spaces. -/
theorem complexify_bijective :
    Function.Bijective (fun t : HOne (complexCoeff Y) ⊤ =>
      ((part Y reCLM.toLinearMap.toAddMonoidHom).mapHOne ⊤ t,
       (part Y imCLM.toLinearMap.toAddMonoidHom).mapHOne ⊤ t)) := by
  constructor
  · intro p q
    refine Quot.inductionOn p ?_
    intro a
    refine Quot.inductionOn q ?_
    intro b h
    exact complexify_injective a b (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro ⟨r,i⟩
    refine Quot.inductionOn r ?_
    intro a
    refine Quot.inductionOn i ?_
    intro b
    refine ⟨clQ (complexifyReal a b),Prod.ext ?_ ?_⟩
    · change clQ ((part Y reCLM.toLinearMap.toAddMonoidHom).mapCode (complexifyReal a b)) = clQ a
      apply congrArg clQ
      suffices h : ((part Y reCLM.toLinearMap.toAddMonoidHom).mapCode (complexifyReal a b)).rep =
          a.rep by
        generalize (part Y reCLM.toLinearMap.toAddMonoidHom).mapCode (complexifyReal a b) = c at *
        cases c; cases a; cases h; rfl
      funext x y
      change ((a.rep x y : ℂ) + (b.rep x y : ℂ) * I).re = _
      simp
    · change clQ ((part Y imCLM.toLinearMap.toAddMonoidHom).mapCode (complexifyReal a b)) = clQ b
      apply congrArg clQ
      suffices h : ((part Y imCLM.toLinearMap.toAddMonoidHom).mapCode (complexifyReal a b)).rep =
          b.rep by
        generalize (part Y imCLM.toLinearMap.toAddMonoidHom).mapCode (complexifyReal a b) = c at *
        cases c; cases b; cases h; rfl
      funext x y
      change ((a.rep x y : ℂ) + (b.rep x y : ℂ) * I).im = _
      simp

abbrev OxCode (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y] :=
  Code (oxCoeff (Coord n) Y) ⊤

abbrev OxOne (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y] :=
  HOne (oxCoeff (Coord n) Y) ⊤

omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem coeff_mixed (x : Y) {u v : Y → ℂ} (hu : u ∈ oxCoeff (Coord n) Y x)
    (hv : v ∈ oxCoeff (Coord n) Y x) (a b : ℂ) :
    (fun t => a * u t + b * v t) ∈ oxCoeff (Coord n) Y x := by
  change ∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ,ℂ) ⊤ _ t at hu hv ⊢
  filter_upwards [hu,hv] with t ht ht'
  exact (contMDiffAt_const.mul ht).add (contMDiffAt_const.mul ht')

def combine (a b : ℂ) (p q : OxCode n Y) : OxCode n Y where
  rep x y := a * p.rep x y + b * q.rep x y
  lift x hx := by
    obtain ⟨u,hu⟩ := p.lift x hx
    obtain ⟨v,hv⟩ := q.lift x hx
    refine ⟨fun t => a * u t + b * v t,?_⟩
    filter_upwards [hu,hv] with y hy hy'
    convert coeff_mixed y hy hy' a b using 1
    funext t
    simp only [Pi.sub_apply]
    ring

omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem combine_respects (a b : ℂ) {p q r s : OxCode n Y}
    (h : Modulo p r) (k : Modulo q s) :
    clQ (combine a b p q) = clQ (combine a b r s) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  refine (eq_classes _ _).mpr ⟨fun t => a * u t + b * v t,fun x hx => ?_⟩
  convert coeff_mixed x (hu x hx) (hv x hx) a b using 1
  funext y
  simp only [combine,Pi.sub_apply]
  ring

def linearPair (a b : ℂ) : OxOne n Y → OxOne n Y → OxOne n Y := by
  refine Quot.lift (fun p => Quot.lift (fun q => clQ (combine a b p q))
    (fun _ _ h => combine_respects a b (mod_refl p) h)) ?_
  intro p q h
  funext v
  exact Quot.inductionOn v (fun r => combine_respects a b h (mod_refl r))

omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem code_ext {p q : OxCode n Y} (he : ∀ x y, p.rep x y = q.rep x y) :
    clQ p = clQ q := by
  have e : p.rep = q.rep := funext fun x => funext (he x)
  cases p; cases q; cases e; rfl

def twist (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y] :
    OxOne n Y × OxOne n Y ≃ OxOne n Y × OxOne n Y where
  toFun t := (linearPair 1 I t.1 t.2,linearPair 1 (-I) t.1 t.2)
  invFun t := (linearPair (1/2) (1/2) t.1 t.2,linearPair (-I/2) (I/2) t.1 t.2)
  left_inv t := by
    obtain ⟨p,q⟩ := t
    refine Quot.inductionOn p ?_
    intro u
    refine Quot.inductionOn q ?_
    intro v
    change (clQ (combine (1/2) (1/2) (combine 1 I u v) (combine 1 (-I) u v)),
      clQ (combine (-I/2) (I/2) (combine 1 I u v) (combine 1 (-I) u v))) = (clQ u,clQ v)
    apply Prod.ext
    · apply code_ext
      intro x y
      simp only [combine]
      ring
    · apply code_ext
      intro x y
      simp only [combine]
      apply Complex.ext <;> simp <;> ring
  right_inv t := by
    obtain ⟨p,q⟩ := t
    refine Quot.inductionOn p ?_
    intro u
    refine Quot.inductionOn q ?_
    intro v
    change (clQ (combine 1 I (combine (1/2) (1/2) u v) (combine (-I/2) (I/2) u v)),
      clQ (combine 1 (-I) (combine (1/2) (1/2) u v) (combine (-I/2) (I/2) u v))) = (clQ u,clQ v)
    apply Prod.ext
    · apply code_ext
      intro x y
      simp only [combine]
      apply Complex.ext <;> simp <;> ring
    · apply code_ext
      intro x y
      simp only [combine]
      apply Complex.ext <;> simp <;> ring

/-- The two ordinary coefficient maps, with conjugation on
constant coefficients before taking the second component. -/
def comparison (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    (t : HOne (complexCoeff Y) ⊤) : OxOne n Y × OxOne n Y :=
  ((complexToOx n Y).mapHOne ⊤ t,(complexToOx n Y).mapHOne ⊤ ((conjugate Y).mapHOne ⊤ t))

omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem comparison_twist (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    (t : HOne (complexCoeff Y) ⊤) :
    comparison n Y t = twist n Y
      ((realToOx (Coord n) Y).mapHOne ⊤ ((part Y reCLM.toLinearMap.toAddMonoidHom).mapHOne ⊤ t),
       (realToOx (Coord n) Y).mapHOne ⊤ ((part Y imCLM.toLinearMap.toAddMonoidHom).mapHOne ⊤ t)) := by
  refine Quot.inductionOn t ?_
  intro p
  let r := (realToOx (Coord n) Y).mapCode ((part Y reCLM.toLinearMap.toAddMonoidHom).mapCode p)
  let i := (realToOx (Coord n) Y).mapCode ((part Y imCLM.toLinearMap.toAddMonoidHom).mapCode p)
  change (clQ ((complexToOx n Y).mapCode p),
      clQ ((complexToOx n Y).mapCode ((conjugate Y).mapCode p))) =
    (clQ (combine 1 I r i),clQ (combine 1 (-I) r i))
  apply Prod.ext
  · apply code_ext
    intro x y
    change p.rep x y = 1 * ↑(p.rep x y).re + I * ↑(p.rep x y).im
    rw [one_mul,mul_comm I,re_add_im]
  · apply code_ext
    intro x y
    change conj (p.rep x y) = 1 * ↑(p.rep x y).re + (-I) * ↑(p.rep x y).im
    apply Complex.ext <;> simp

variable [CompactSpace Y] [T2Space Y]

theorem comparison_bijective {om : Forms n Y} (ho : Kahler om) :
    Function.Bijective (comparison n Y) := by
  let r := Equiv.ofBijective _ (realPeriodComparison ho)
  let e := Equiv.ofBijective _ (complexify_bijective (Y := Y))
  let F := (e.trans (Equiv.prodCongr r r)).trans (twist n Y)
  have he : comparison n Y = F := funext (comparison_twist n Y)
  rw [he]
  exact F.bijective

theorem complex_surjective {om : Forms n Y} (ho : Kahler om) :
    Function.Surjective ((complexToOx n Y).mapHOne ⊤) := by
  intro t
  obtain ⟨z,hz⟩ := (comparison_bijective ho).surjective (t,t)
  exact ⟨z,congrArg Prod.fst hz⟩

abbrev PrimitiveClasses (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y] :=
  LocalPrimitives.Forms (complexCoeff Y) (oxCoeff (Coord n) Y) ⊤

abbrev zeroO (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y] : OxOne n Y :=
  clQ (unrestricted (oxCoeff (Coord n) Y) ⊤ 0)

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] in
theorem connecting_injective :
    Function.Injective (LocalPrimitives.delta (K := complexCoeff Y)
      (L := oxCoeff (Coord n) Y) (D := ⊤)) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro p q h
  obtain ⟨g,hg⟩ := (eq_classes p.code q.code).mp h
  have hol : MDifferentiable 𝓘(ℂ, Coord n) 𝓘(ℂ, ℂ) g := by
    intro y
    have h₁ := (oxCoeff (Coord n) Y y).sub_mem (q.reg y trivial) (p.reg y trivial)
    have h₂ : q.code.rep y - p.code.rep y - g ∈ oxCoeff (Coord n) Y y :=
      complexToOx n Y y _ (hg y trivial)
    have h₃ : ∀ᶠ x in 𝓝 y, ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, ℂ) ⊤ g x := by
      have h' := (oxCoeff (Coord n) Y y).sub_mem h₁ h₂
      rw [sub_sub_cancel] at h'
      exact h'
    exact h₃.self_of_nhds.mdifferentiableAt (by simp)
  apply Quotient.sound
  change LocalPrimitives.Same p q
  intro x hx
  have hc : g ∈ complexCoeff Y x := ⟨g x,hol.isLocallyConstant.eventually_eq x⟩
  simpa only [sub_add_cancel] using (complexCoeff Y x).add_mem (hg x hx) hc

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] in
theorem primitive_kernel (t : HOne (complexCoeff Y) ⊤) :
    (complexToOx n Y).mapHOne ⊤ t = zeroO n Y ↔
      ∃! w : PrimitiveClasses n Y, LocalPrimitives.delta w = t := by
  constructor
  · intro ht
    obtain ⟨a,ha⟩ := LocalPrimitives.primitive_of_zero (complexToOx n Y) t ht.symm
    refine ⟨LocalPrimitives.form a,ha,fun b hb => ?_⟩
    exact connecting_injective (hb.trans ha.symm)
  · rintro ⟨a,rfl,_⟩
    exact LocalPrimitives.map_delta (complexToOx n Y) a

def conjugatePeriod (w : PrimitiveClasses n Y) : OxOne n Y :=
  (complexToOx n Y).mapHOne ⊤ ((conjugate Y).mapHOne ⊤ (LocalPrimitives.delta w))

/-- Conjugating the periods of locally exact forms parametrizes the
entire cohomology of O, with no choices of bases or cycles. -/
theorem conjugatePeriod_bijective {om : Forms n Y} (ho : Kahler om) :
    Function.Bijective (conjugatePeriod (n := n) (Y := Y)) := by
  constructor
  · intro u v he
    apply connecting_injective
    apply (comparison_bijective ho).injective
    exact Prod.ext ((LocalPrimitives.map_delta (complexToOx n Y) u).trans
      (LocalPrimitives.map_delta (complexToOx n Y) v).symm) he
  · intro t
    obtain ⟨z,hz⟩ := (comparison_bijective ho).surjective (zeroO n Y,t)
    obtain ⟨a,ha,_⟩ := (primitive_kernel (n := n) z).mp (congrArg Prod.fst hz)
    exact ⟨a,by rw [conjugatePeriod,ha]; exact congrArg Prod.snd hz⟩

section Curve
open RelativeDifferential

variable {C : Type} [TopologicalSpace C] [ChartedSpace (Coord 1) C]
  [IsManifold 𝓘(ℂ, Coord 1) ∞ C] [MeasurableSpace C] [BorelSpace C] [T2Space C] [CompactSpace C]

/-- The map of a single curve to the zero-dimensional base. -/
def pointMap (C : Type) : C → Coord 0 := fun _ => 0

abbrev CurveDifferentials (C : Type) [TopologicalSpace C] [ChartedSpace (Coord 1) C] :=
  Omega (Coord 1) (Coord 0) (pointMap C) ⊤

omit [ChartedSpace (Coord 1) C] [IsManifold 𝓘(ℂ, Coord 1) ∞ C]
  [MeasurableSpace C] [BorelSpace C] [T2Space C] [CompactSpace C] in
theorem basic_point : complexCoeff C = basic (Coord 0) (pointMap C) := by
  funext x
  apply AddSubgroup.ext
  intro v
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨fun _ => c,(analyticGerms_iff (Coord 0) _ _).mpr
      (Eventually.of_forall fun _ => contMDiffAt_const),hc⟩
  · rintro ⟨a,_,ha⟩
    exact ⟨a 0,ha⟩

/-- In dimension one these are all holomorphic one-forms, with
holomorphic coefficients obeying the usual Jacobian rule. -/
def curvePrimitive (C : Type) [TopologicalSpace C] [ChartedSpace (Coord 1) C]
    [IsManifold 𝓘(ℂ, Coord 1) ∞ C] :
    PrimitiveClasses 1 C ≃ CurveDifferentials C := by
  let _ : IsManifold 𝓘(ℂ, Coord 1) 1 C := IsManifold.of_le (n := ∞) (by simp)
  unfold PrimitiveClasses
  rw [basic_point]
  have hf : ContMDiff 𝓘(ℂ, Coord 1) 𝓘(ℂ, Coord 0) ⊤ (pointMap C) := contMDiff_const
  exact poincare hf (fun _ _ => ⟨0,@Subsingleton.elim (Coord 0) _ _ _⟩) (by simp [Coord]) ⊤

def curvePeriods (w : CurveDifferentials C) : HOne (complexCoeff C) ⊤ :=
  LocalPrimitives.delta ((curvePrimitive C).symm w)

omit [MeasurableSpace C] [BorelSpace C] [T2Space C] in
theorem curve_kernel (t : HOne (complexCoeff C) ⊤) :
    (complexToOx 1 C).mapHOne ⊤ t = zeroO 1 C ↔
      ∃! w : CurveDifferentials C, curvePeriods w = t := by
  constructor
  · intro ht
    obtain ⟨a,ha,_⟩ := (primitive_kernel t).mp ht
    refine ⟨curvePrimitive C a,?_,?_⟩
    · change LocalPrimitives.delta ((curvePrimitive C).symm (curvePrimitive C a)) = t
      rw [Equiv.symm_apply_apply,ha]
    intro b hb
    apply (curvePrimitive C).symm.injective
    rw [Equiv.symm_apply_apply]
    exact connecting_injective (hb.trans ha.symm)
  · rintro ⟨a,rfl,_⟩
    exact LocalPrimitives.map_delta (complexToOx 1 C) _

/-- Degree-one Hodge decomposition on the actual coefficient cohomology
of a compact Kähler curve. The first summand is the period image of
holomorphic differentials. Its conjugate projects isomorphically to
H¹(O). Both projections together identify every complex class uniquely. -/
theorem degreeOneHodgeComparison {om : Forms 1 C} (ho : Kahler om) :
    Function.Bijective ((realToOx (Coord 1) C).mapHOne ⊤) ∧
    Function.Injective (curvePeriods (C := C)) ∧
    (∀ t : HOne (complexCoeff C) ⊤,
      (complexToOx 1 C).mapHOne ⊤ t = zeroO 1 C ↔
        ∃! w : CurveDifferentials C, curvePeriods w = t) ∧
    Function.Surjective ((complexToOx 1 C).mapHOne ⊤) ∧
    Function.Bijective (fun w : CurveDifferentials C =>
      (complexToOx 1 C).mapHOne ⊤ ((conjugate C).mapHOne ⊤ (curvePeriods w))) ∧
    Function.Bijective (comparison 1 C) :=
  ⟨realPeriodComparison ho,connecting_injective.comp (curvePrimitive C).symm.injective,
    curve_kernel,complex_surjective ho,
    (conjugatePeriod_bijective ho).comp (curvePrimitive C).symm.bijective,
    comparison_bijective ho⟩

end Curve

end RealPeriod
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
