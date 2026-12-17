import ComplexFiberBundle.Geometry.PeriodMaps.PeriodConnectionDescent
import ComplexFiberBundle.Geometry.PeriodMaps.HorizontalLineCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open scoped Manifold ContDiff Topology unitInterval
open Filter
universe u v w
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]




/-- A singular integer one-cocycle is a map on the group of paths
modulo singular two-boundaries. Restriction to cycles realizes H¹
as the integral dual of H₁, compatibly with all pullbacks. -/
abbrev Cocycle (X : Type u) [TopologicalSpace X] := PathQuotient X →+ ℤ

def coboundarySetoid (X : Type u) [TopologicalSpace X] : Setoid (Cocycle X) where
  r L M := ∃ u : X → ℤ, ∀ p : C(I,X), L (pathClass p) =
    M (pathClass p) - u (p 1) + u (p 0)
  iseqv := by
    refine ⟨fun L => ⟨0, by simp⟩, ?_, ?_⟩
    · rintro L M ⟨u,h⟩
      refine ⟨-u, fun p => ?_⟩
      rw [h]
      simp only [Pi.neg_apply]
      abel
    · rintro L M N ⟨u,h⟩ ⟨v,k⟩
      refine ⟨u + v, fun p => ?_⟩
      rw [h,k]
      simp only [Pi.add_apply]
      abel

abbrev IntegralHOne (X : Type u) [TopologicalSpace X] := Quotient (coboundarySetoid X)

def integerPeriod (a : Anchors X) : IntegralHOne X ≃ Lattice X where
  toFun := Quotient.lift (fun L => L.comp (endpointBoundary X).ker.subtype) (by
    intro L M h
    obtain ⟨u,hu⟩ := h
    exact AddMonoidHom.ext (eq_on_integralH1 L M u hu))
  invFun m := Quotient.mk _ (m.comp a.retract)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with | h L =>
    apply Quotient.sound
    refine ⟨fun x => L (a.u x),fun p => ?_⟩
    change L (a.correct (pathClass p)) = _
    rw [a.correct_path,map_sub,map_sub]
    abel
  right_inv := by
    intro m
    apply AddMonoidHom.ext
    intro z
    exact congrArg m (a.fixed z)

/-- Integral and complex periods admit simultaneous coordinates, so
tensoring the integral local system by holomorphic functions gives
precisely the complex period bundle. -/
def complexCoordinates (b : Mark X) : Periods X ≃ (Fin b.rank → ℂ) where
  toFun v i := v (b.gen i)
  invFun := b.combine
  left_inv _ := b.agree (fun i => b.combine_gen _ i)
  right_inv v := funext (fun i => b.combine_gen v i)

def integerCoordinates (b : Mark X) : Lattice X ≃+ (Fin b.rank → ℤ) where
  toFun v i := v (b.gen i)
  invFun v := {
    toFun x := ∑ i, b.coords x i * v i
    map_zero' := by simp
    map_add' := by intro x y; simp [add_mul,Finset.sum_add_distrib] }
  left_inv := by
    intro v
    apply b.agree
    intro i
    change ∑ j, b.coords (b.gen i) j * v (b.gen j) = v (b.gen i)
    rw [Finset.sum_eq_single i]
    · simp [Mark.gen]
    · intro j _ hj
      simp [Mark.gen,flag_miss hj]
    · simp
  right_inv := by
    intro v
    funext i
    change ∑ j, b.coords (b.gen i) j * v j = v i
    rw [Finset.sum_eq_single i]
    · simp [Mark.gen]
    · intro j _ hj
      simp [Mark.gen,flag_miss hj]
    · simp
  map_add' _ _ := rfl

theorem same_coordinates (b : Mark X) (m : Lattice X) (i : Fin b.rank) :
    complexCoordinates b (integral m) i = ((integerCoordinates b m i : ℤ) : ℂ) := rfl

theorem integerPeriod_pull (a : Anchors X) (d : Anchors S) (g : C(X,S)) (u : Cocycle S) :
    integerPeriod a (Quotient.mk _ (u.comp (chains g))) =
      (integerPeriod d (Quotient.mk _ u)).comp (homology g) := rfl


variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Ordinary analytic variation of horizontal frames. Frame scalars
need not be holomorphic relative to arbitrary point bases. Their
transition functions must be holomorphic in the parameter. -/
def FrameGerm (L : E → DeRham X) (x : E) : Prop :=
  ∃ (F : E → FramedLine X) (U : X → Set X) (W : X → X → E → UnitsA),
    (∀ᶠ t in 𝓝 x, line (F t) = L t) ∧
    (∀ i, IsOpen (U i) ∧ i ∈ U i) ∧
    (∀ i (p : C(I,X)), (∀ s, p s ∈ U i) → ∀ t,
      F t (pathClass p) = W i (p 1) t - W i (p 0) t) ∧
    (∀ i j z, z ∈ U i → z ∈ U j →
      ∀ᶠ z' in 𝓝 z, W i z' - W j z' = W i z - W j z) ∧
    (∀ i j z, z ∈ U i → z ∈ U j →
      DifferentiableAt ℂ (fun t => value (W i z t - W j z t)) x)

def analyticScalars (x : E) : AddSubgroup (E → UnitsA) where
  carrier := {f | DifferentiableAt ℂ (fun t => value (f t)) x}
  zero_mem' := differentiableAt_const _
  add_mem' := by
    intro f g hf hg
    change DifferentiableAt ℂ (fun t => value (f t)) x at hf
    change DifferentiableAt ℂ (fun t => value (g t)) x at hg
    exact hf.mul hg
  neg_mem' := by
    intro f hf
    change DifferentiableAt ℂ (fun t => value (f t)) x at hf
    change DifferentiableAt ℂ (fun t => ((f t).toMul⁻¹ : ℂˣ).val) x
    simp only [Units.val_inv_eq_inv_val]
    exact hf.inv (value_ne _)

theorem frames_iff (A : FiberData X) (L : E → DeRham X) (x : E) :
    FrameGerm L x ↔ HolLineAt L x := by
  classical
  constructor
  · rintro ⟨F,U,W,hF,ho,hp,_,ht⟩
    let R : PathQuotient X →+ (E → UnitsA) := {
      toFun := fun z t => F t z
      map_zero' := funext fun t => map_zero (F t)
      map_add' := fun a b => funext fun t => map_add (F t) a b }
    let H := analyticScalars x
    let q := QuotientAddGroup.mk' H
    let v (z : X) := q (W z z)
    have hq (i z : X) (hz : z ∈ U i) : q (W i z) = v z := by
      apply sub_eq_zero.mp
      rw [show v z = q (W z z) by rfl, ←map_sub q (W i z) (W z z)]
      exact (QuotientAddGroup.eq_zero_iff _).mpr (ht i z z hz (ho z).2)
    have hc (p : C(I,X)) : (q.comp R) (pathClass p) = v (p 1) - v (p 0) := by
      apply endpoint_formula_of_local (q.comp R) v _ p
      intro i
      refine ⟨U i,(ho i).1,(ho i).2,?_⟩
      intro r hr
      have he : R (pathClass r) = W i (r 1) - W i (r 0) := funext (hp i r hr)
      rw [AddMonoidHom.comp_apply,he,map_sub,hq _ _ (hr 1),hq _ _ (hr 0)]
    apply (hol_line A.a L x).mpr
    intro z
    have hz := eq_on_integralH1 (q.comp R) 0 (fun y => -v y)
      (by intro p;rw [hc,AddMonoidHom.zero_apply];abel) z
    have hm : R z.val ∈ H := (QuotientAddGroup.eq_zero_iff _).mp hz
    have hh : DifferentiableAt ℂ (fun t => value (F t z.val)) x := hm
    apply hh.congr_of_eventuallyEq
    filter_upwards [hF] with t h
    rw [←h]
    rfl
  · rintro ⟨F,hF,h⟩
    obtain ⟨U,w,hw,hs⟩ := A.horizontal
    refine ⟨F,U,(fun i z t => F t (w i z)),hF,
      fun i => ⟨(hw i).1,(hw i).2.1⟩,?_,?_,?_⟩
    · intro i p hp t
      exact frame_formula (hw i).2.2 (F t) p hp
    · intro i j z hi hj
      filter_upwards [hs i j z hi hj] with z' hz
      funext t
      simp only [Pi.sub_apply,←map_sub,hz]
    · intro i j z _ _
      simpa only [map_sub] using h (w i z - w j z)

variable {f : X → S}

/-- The integral homology class of a closed singular path. -/
def loop (p : C(I,X)) (hp : p 1 = p 0) : IntegralH1 X :=
  ⟨pathClass p,by
    change endpointBoundary X (pathClass p) = 0
    rw [endpointBoundary_pathClass,hp,sub_self]⟩

/-- A presentation of the linear and nonlinear flat holomorphic bundles
by their product charts. Holomorphicity is tested in arbitrary complex
parameter spaces. The connection is encoded by horizontal germs.
In particular descent requires a horizontal lift through every chosen
representative, and a continuous lift is horizontal whenever its
class is horizontal. -/
structure FlatComparison (f : X → S) where
  data : ∀ s, FiberData (CurveFiber f s)
  chart : ∀ s, ProductMark f s
  compare : ∀ s, Q f s ≃ DR f s
  integerPeriods : ∀ s, IntegralHOne (CurveFiber f s) ≃ VZ f s
  evaluateInteger : ∀ s (u : Cocycle (CurveFiber f s)) (z : IntegralH1 (CurveFiber f s)),
    integerPeriods s (Quotient.mk _ u) z = u z.val
  simultaneous : ∀ s (m : VZ f s) (i : Fin (data s).b.rank),
    complexCoordinates (data s).b (integral m) i =
      ((integerCoordinates (data s).b m i : ℤ) : ℂ)
  formula : ∀ (s : S) (v : V f s) (z : IntegralH1 (CurveFiber f s)),
    value (monodromy (compare s (reduce v)) z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * v z)
  loopTransport : ∀ (s : S) (v : V f s) (p : C(I,CurveFiber f s)) (hp : p 1 = p 0)
    (L : FramedLine (CurveFiber f s)), line L = compare s (reduce v) →
      value (L (pathClass p)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * v (loop p hp))
  quotientProduct : ∀ s (D : ProductMark f s) (u : ↥D.U),
    Function.Bijective (D.quotientCoord u)
  lineProduct : ∀ s (D : ProductMark f s) (u : ↥D.U),
    Function.Bijective (D.deRhamCoord u)
  fixedTransition : ∀ s t (D : ProductMark f s) (B : ProductMark f t)
    y (hy : y ∈ D.U ∩ B.U), ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ D.U ∩ B.U,
    marked (D.switchMap B z hz) = marked (D.switchMap B y hy)
  quotientTransition : ∀ s t (D : ProductMark f s) (B : ProductMark f t)
    y (hy : y ∈ D.U ∩ B.U) (p : Q f y),
    D.quotientCoord ⟨y,hy.1⟩ p =
      pullTorus (D.switchMap B y hy) (B.quotientCoord ⟨y,hy.2⟩ p)
  lineTransition : ∀ s t (D : ProductMark f s) (B : ProductMark f t)
    y (hy : y ∈ D.U ∩ B.U) (L : DR f y),
    D.deRhamCoord ⟨y,hy.1⟩ L =
      pullLine (D.switchMap B y hy) (B.deRhamCoord ⟨y,hy.2⟩ L)
  translated : ∀ s (D : ProductMark f s) (u : ↥D.U) (v : V f u.val) (m : VZ f u.val),
    D.linearCoord u (v + integral m) = D.linearCoord u v + integral (D.integralCoord u m)
  markedFormula : ∀ s (D : ProductMark f s) (u : ↥D.U) (p : Q f u.val),
    D.deRhamCoord u (compare u.val p) = compare s (D.quotientCoord u p)
  biholomorphic : ∀ s (E : Type w) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : E → Q f s) (x : E),
    HolLineAt (fun y => compare s (p y)) x ↔ HolTorusAt p x
  horizontalFrames : ∀ s (E : Type w) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : E → Q f s) (x : E),
    FrameGerm (fun y => compare s (p y)) x ↔ HolTorusAt p x
  linearDescent : ∀ s (D : ProductMark f s) (T : Type w) [TopologicalSpace T]
    (u : T → ↥D.U) (v : ∀ y, V f (u y).val) (x : T),
    (∀ z, ContinuousAt (fun y => D.linearCoord (u y) (v y) z) x) →
    (constantAt (fun y => D.quotientCoord (u y) (reduce (v y))) x ↔
      constantAt (fun y => D.linearCoord (u y) (v y)) x)
  lifting : ∀ s (T : Type w) [TopologicalSpace T] (p : T → Q f s) (x : T)
    (v : V f s), reduce v = p x →
    (constantAt p x ↔ ∃ w : T → V f s, w x = v ∧ constantAt w x ∧
      ∀ᶠ y in 𝓝 x, reduce (w y) = p y)
  flat : ∀ s (D : ProductMark f s) (T : Type w) [TopologicalSpace T]
    (u : T → ↥D.U) (p : ∀ y, Q f (u y).val) (x : T),
    constantAt (fun y => monodromy (D.deRhamCoord (u y) (compare (u y).val (p y)))) x ↔
      constantAt (fun y => D.quotientCoord (u y) (p y)) x

def FlatComparison.total (C : FlatComparison.{u,v,w} f) :
    (Σ s, Q f s) ≃ (Σ s, DR f s) := Equiv.sigmaCongrRight C.compare

theorem FlatComparison.over (C : FlatComparison.{u,v,w} f) (p : Σ s, Q f s) :
    (C.total p).1 = p.1 := rfl

/-- Comparison is uniquely determined on every fiber by the character of
each cycle. This also proves independence from the choice of integral bases. -/
theorem FlatComparison.unique (C B : FlatComparison.{u,v,w} f) (s : S) :
    C.compare s = B.compare s := by
  apply Equiv.ext
  intro p
  induction p using Quotient.inductionOn with | h v =>
  apply (C.data s).a.holonomyEquiv.injective
  apply AddMonoidHom.ext
  intro z
  exact value_injective ((C.formula s v z).trans (B.formula s v z).symm)

/-- The integral period quotient and the path-transport character model.
Holomorphicity and descent are expressed in marked product charts.
Identification with holomorphic bundles with connection is separate. -/
theorem characterPeriodComparison (f : X → S) (family : SmoothProjectiveCurves f)
    (g : ℕ) (hg : 2 ≤ g) (genus : ∀ s : S, HasGenus (CurveFiber f s) g) :
    Nonempty (FlatComparison.{u,v,w} f) := by
  classical
  let A (s : S) : FiberData (CurveFiber f s) := Classical.choice (fiber_data family s (genus s))
  let e (s : S) := fiberIso (A s).a (A s).b
  have markedIso (s : S) (D : ProductMark f s) (u : ↥D.U) (p : Q f u.val) :
      D.deRhamCoord u (e u.val p) = e s (D.quotientCoord u p) :=
    fiber_natural (A s).a (A s).b (A u.val).a (A u.val).b (D.homeo u) p
  exact ⟨{
    data := A
    chart := fun s => Classical.choice (product_marking family g hg genus s)
    compare := e
    integerPeriods := fun s => integerPeriod (A s).a
    evaluateInteger := fun _ _ _ => rfl
    simultaneous := fun s => same_coordinates (A s).b
    formula := by
      intro s v z
      unfold e
      rw [fiber_formula]
      rfl
    loopTransport := by
      intro s v p hp L hL
      change value (monodromy (line L) (loop p hp)) = _
      rw [hL]
      unfold e
      rw [fiber_formula]
      rfl
    quotientProduct := fun _ D => D.quotient_bijective
    lineProduct := fun _ D => D.dR_bijective A
    fixedTransition := fun _ _ D B => locally_fixed family D B
    quotientTransition := fun _ _ D B => D.quotient_change B
    lineTransition := fun _ _ D B => D.line_change B A
    translated := fun _ D => D.linear_translate
    markedFormula := markedIso
    biholomorphic := fun s _ _ _ p x => fiber_holomorphic (A s).a (A s).b p x
    horizontalFrames := fun s _ _ _ p x =>
      (frames_iff (A s) _ x).trans (fiber_holomorphic (A s).a (A s).b p x)
    linearDescent := fun s D _ _ u v x hc =>
      quotient_descends (A s).b (fun y => D.linearCoord (u y) (v y)) x hc
    lifting := fun _ _ _ p x v hv => horizontal_lift p x v hv
    flat := by
      intro s D T _ u p x
      have he (y : T) : monodromy (D.deRhamCoord (u y) (e (u y).val (p y))) =
          torusCharacter (D.quotientCoord (u y) (p y)) :=
        (congrArg monodromy (markedIso s D (u y) (p y))).trans (fiber_formula _ _ _)
      constructor
      · intro h
        filter_upwards [h] with y hy
        rw [he,he] at hy
        exact torusCharacter_inj hy
      · intro h
        filter_upwards [h] with y hy
        rw [he,he,hy] }⟩

end

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
