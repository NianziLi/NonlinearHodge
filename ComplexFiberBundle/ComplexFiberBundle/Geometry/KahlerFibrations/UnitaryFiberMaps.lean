import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerLiftVariation

/-! Li–Sheng, proof of Proposition 4.10. Transport is defined on the actual
level sets. We compute its derivative in adapted fiber slices and recover
complex linearity from preservation of the two real tensors. -/

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval)
open ComplexFiberBundle.Geometry.ParallelTransport

namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u
variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f} {A : OneZeroConnection P}
  {M : FiberMetric P} {d : DbarCoefficients n m S Y}
  {s t : S} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def trajectory (H : CompleteConnection A) (p : Leg n s t) (x : FiberAt f s) : ℝ → X :=
  Classical.choose (existsLift H p x)

lemma trajectorySpec (H : CompleteConnection A) (p : Leg n s t) (x : FiberAt f s) :
    trajectory H p x 0 = x.val ∧ Lifts A p.curve (trajectory H p x) :=
  Classical.choose_spec (existsLift H p x)

def send (H : CompleteConnection A) (p : Leg n s t) (x : FiberAt f s) : FiberAt f t :=
  ⟨trajectory H p x 1,(liftBase (trajectorySpec H p x).2 1 timeOne).trans p.finish⟩

lemma sendBack (H : CompleteConnection A) (p : Leg n s t) (x : FiberAt f s) :
    send H p.reverse (send H p x) = x := by
  have init : trajectory H p.reverse (send H p x) 0 = trajectory H p x (1-0) :=
    (trajectorySpec H p.reverse (send H p x)).1.trans
      (congrArg (trajectory H p x) (sub_zero (1 : ℝ))).symm
  have e := uniqueLift p.reverse.smooth (trajectorySpec H p.reverse (send H p x)).2
    (reverseLift p (trajectorySpec H p x).2) init 1 timeOne
  apply Subtype.ext
  exact e.trans ((congrArg (trajectory H p x) (sub_self (1 : ℝ))).trans
    (trajectorySpec H p x).1)

def parallel (H : CompleteConnection A) (p : Leg n s t) : FiberAt f s ≃ FiberAt f t where
  toFun := send H p
  invFun := send H p.reverse
  left_inv := sendBack H p
  right_inv := by
    intro x
    have h := sendBack H p.reverse x
    rw [Leg.reverse_reverse] at h
    exact h

def walk (H : CompleteConnection A) : {s t : S} → Route n s t → FiberAt f s ≃ FiberAt f t
  | _,_,.atom p => parallel H p
  | _,_,.append p q => (walk H p).trans (walk H q)

/-- Joint smoothness allows both the source fiber and the destination
fiber to depend on the parameter. -/
theorem familyEndpoint (H : CompleteConnection A) (s t : Q → S)
    (p : ∀ q, Leg n (s q) (t q)) (x : ∀ q, FiberAt f (s q))
    (θ : Q → Coord n) (a : Q) (hθ : ContDiffAt ℝ ∞ θ a)
    (hp : Family n θ (fun q => (p q).curve) a)
    (hx : Plot P (fun q => (x q).val) a) :
    Plot P (fun q => (parallel H (p q) (x q)).val) a := by
  let c := fun q => trajectory H (p q) (x q)
  have start : (fun q => c q 0) = fun q => (x q).val :=
    funext fun q => (trajectorySpec H (p q) (x q)).1
  have init : Plot P (fun q => c q 0) a := by rw [start]; exact hx
  exact smoothLift hθ hp c (fun q => (trajectorySpec H (p q) (x q)).2) init 1 timeOne

/-- Smooth maps of level sets are tested on smooth parametrizations in
ambient bundle coordinates. -/
def FiberSmooth (P : ComplexBundle n m Y f) (T : FiberAt f s → FiberAt f t) : Prop :=
  ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q],
    ∀ (x : Q → FiberAt f s) (a : Q), Plot P (fun q => (x q).val) a →
      Plot P (fun q => (T (x q)).val) a

lemma parallelSmooth (H : CompleteConnection A) (p : Leg n s t) :
    FiberSmooth P (parallel H p) := by
  intro Q _ _ x a hx
  exact familyEndpoint H (fun _ => s) (fun _ => t) (fun _ => p) x
    (fun _ => 0) a contDiff_const.contDiffAt (fixedFamily p.smooth a) hx

lemma routeSmooth (H : CompleteConnection A) (p : Route n s t) :
    FiberSmooth P (walk H p) ∧ FiberSmooth P (walk H p).symm := by
  induction p with
  | atom p => exact ⟨parallelSmooth H p,parallelSmooth H p.reverse⟩
  | append p q hp hq =>
    constructor
    · intro Q _ _ x a hx
      exact hq.1 Q (fun z => walk H p (x z)) a (hp.1 Q x a hx)
    · intro Q _ _ x a hx
      exact hp.2 Q (fun z => (walk H q).symm (x z)) a (hq.2 Q x a hx)

def PreservesReadings (M : FiberMetric P) (T : FiberAt f s → FiberAt f t) : Prop :=
  ∀ (x : Coord m → FiberAt f s) (a : Coord m),
    (∀ᶠ q in 𝓝 a, Plot P (fun y => (x y).val) q) →
    ∀ (v w : Coord m) (i j : S × Y), (x a).val ∈ (P.chart i).source →
      (T (x a)).val ∈ (P.chart j).source →
      reading M i (fun q => (x q).val) a v w =
        reading M j (fun q => (T (x q)).val) a v w

lemma parallelReadings (h : AssociatedKahler M d A) (H : CompleteConnection A)
    (p : Leg n s t) : PreservesReadings M (parallel H p) := by
  intro x a hx v w i j hi hj
  let c := fun q => trajectory H p (x q)
  have e : (fun q => c q 0) = fun q => (x q).val :=
    funext fun q => (trajectorySpec H p (x q)).1
  have init : ∀ᶠ q in 𝓝 a, Plot P (fun y => c y 0) q := by rw [e]; exact hx
  have hi' : c a 0 ∈ (P.chart i).source := by
    change trajectory H p (x a) 0 ∈ (P.chart i).source
    rw [(trajectorySpec H p (x a)).1]
    exact hi
  have eq := liftsPreserve h p.smooth c (fun q => (trajectorySpec H p (x q)).2)
    a init v w i j hi' hj
  rw [e] at eq
  exact eq

lemma routeReadings (h : AssociatedKahler M d A) (H : CompleteConnection A)
    (p : Route n s t) : PreservesReadings M (walk H p) := by
  induction p with
  | atom p => exact parallelReadings h H p
  | append p q hp hq =>
    intro x a hx v w i j hi hj
    let y := fun r => walk H p (x r)
    have hy : ∀ᶠ r in 𝓝 a, Plot P (fun z => (y z).val) r :=
      hx.mono fun r hr => (routeSmooth H p).1 _ x r hr
    obtain ⟨k,hk⟩ := P.covers (y a).val
    exact (hp x a hx v w i k hi hk).trans (hq y a hy v w k j hk hj)

/-- The chart slice at the fixed base coordinate, extended by its center
outside the level set to obtain a total function for the Fréchet derivative. -/
def slice (P : ComplexBundle n m Y f) (x : FiberAt f s) (i : S × Y)
    (v : Coord m) : FiberAt f s := by
  classical
  exact if h : f ((P.chart i).symm ((P.chart i x.val).1,v)) = s then
    ⟨(P.chart i).symm ((P.chart i x.val).1,v),h⟩ else x

lemma sliceChart (P : ComplexBundle n m Y f) (x : FiberAt f s) (i : S × Y)
    (hi : x.val ∈ (P.chart i).source) (v : Coord m)
    (hv : ((P.chart i x.val).1,v) ∈ (P.chart i).target) :
    (slice P x i v).val ∈ (P.chart i).source ∧
      P.chart i (slice P x i v).val = ((P.chart i x.val).1,v) := by
  classical
  let y := (P.chart i).symm ((P.chart i x.val).1,v)
  have hy : y ∈ (P.chart i).source := (P.chart i).map_target hv
  have eb : chartAt (Coord n) i.1 (f y) = chartAt (Coord n) i.1 (f x.val) := by
    calc
      _ = (P.chart i y).1 := congrArg Prod.fst (P.chart_eq i y hy).symm
      _ = (P.chart i x.val).1 := by
        have ey : P.chart i y = ((P.chart i x.val).1,v) := (P.chart i).right_inv hv
        rw [ey]
      _ = _ := congrArg Prod.fst (P.chart_eq i x.val hi)
  have fy : f ((P.chart i).symm ((P.chart i x.val).1,v)) = s :=
    ((chartAt (Coord n) i.1).injOn (P.inBase i y hy) (P.inBase i _ hi) eb).trans x.property
  unfold slice
  rw [dif_pos fy]
  exact ⟨hy,(P.chart i).right_inv hv⟩

lemma sliceCenter (P : ComplexBundle n m Y f) (x : FiberAt f s) (i : S × Y)
    (hi : x.val ∈ (P.chart i).source) : slice P x i (P.chart i x.val).2 = x := by
  have h := sliceChart P x i hi _ ((P.chart i).map_source hi)
  exact Subtype.ext ((P.chart i).injOn h.1 hi h.2)

lemma sliceSmooth (P : ComplexBundle n m Y f) (x : FiberAt f s) (i : S × Y)
    (hi : x.val ∈ (P.chart i).source) (v : Coord m)
    (hv : ((P.chart i x.val).1,v) ∈ (P.chart i).target) :
    Plot P (fun z => (slice P x i z).val) v := by
  have d : ContDiff ℝ ∞ (fun z : Coord m => ((P.chart i x.val).1,z)) :=
    contDiff_const.prodMk contDiff_id
  have near : ∀ᶠ z in 𝓝 v, ((P.chart i x.val).1,z) ∈ (P.chart i).target :=
    d.continuous.continuousAt.eventually ((P.chart i).open_target.eventually_mem hv)
  refine plotOfChart (P := P) (i := i)
    (near.mono fun z hz => (sliceChart P x i hi z hz).1) ?_
  exact d.contDiffAt.congr_of_eventuallyEq
    (near.mono fun z hz => (sliceChart P x i hi z hz).2)

/-- The derivative on the vertical tangent, using source and target fiber coordinates. -/
def fiberD (P : ComplexBundle n m Y f) (T : FiberAt f s → FiberAt f t)
    (x : FiberAt f s) (i j : S × Y) : Coord m →L[ℝ] Coord m :=
  (ContinuousLinearMap.snd ℝ (Coord n) (Coord m)).comp
    (fderiv ℝ (fun z => P.chart j (T (slice P x i z)).val) (P.chart i x.val).2)

/-- Both identities hold at every point and in every pair of admissible charts. -/
def IsUnitary (M : FiberMetric P) (T : FiberAt f s → FiberAt f t) : Prop :=
  ∀ x : FiberAt f s, ∀ i j, x.val ∈ (P.chart i).source → (T x).val ∈ (P.chart j).source →
    let z := P.chart i x.val
    let y := P.chart j (T x).val
    let D := fiberD P T x i j
    HasFDerivAt (fun q => (P.chart j (T (slice P x i q)).val).2) D z.2 ∧
    (∀ a, D (P.J i z a) = P.J j y (D a)) ∧
    (∀ a b, M.form j y (D a) (D b) = M.form i z a b)

private lemma complexLinear (M : FiberMetric P) (i j : S × Y)
    (z y : TotalModel n m) (hz : z ∈ (P.chart i).target) (hy : y ∈ (P.chart j).target)
    (D : Coord m →L[ℝ] Coord m)
    (hw : ∀ a b, M.form j y (D a) (D b) = M.form i z a b)
    (hg : ∀ a b, M.form j y (D a) (P.J j y (D b)) = M.form i z a (P.J i z b))
    (v : Coord m) : D (P.J i z v) = P.J j y (D v) := by
  by_contra hn
  have hp := M.positive j y hy _ (sub_ne_zero.mpr hn)
  have ej : P.J j y (D (P.J i z v) - P.J j y (D v)) =
      P.J j y (D (P.J i z v)) + D v := by
    rw [map_sub,P.square_J j y hy,sub_neg_eq_add]
  rw [ej,map_sub,ContinuousLinearMap.sub_apply,map_add,map_add,
    M.hermitian j y hy (D v) (D (P.J i z v)),
    M.skew j y hy (P.J j y (D v)) (D v),
    hg (P.J i z v) (P.J i z v),hw (P.J i z v) v,hw v (P.J i z v),hg v v,
    P.square_J i z hz,map_neg] at hp
  simpa only [neg_add_cancel,add_neg_cancel,sub_zero,lt_self_iff_false] using hp

lemma unitaryOfReadings (M : FiberMetric P) (T : FiberAt f s → FiberAt f t)
    (ht : FiberSmooth P T) (h : PreservesReadings M T) : IsUnitary M T := by
  intro x i j hi hj
  let a := (P.chart i x.val).2
  let u := slice P x i
  let D := fiberD P T x i j
  have hu : u a = x := sliceCenter P x i hi
  have ca : ((P.chart i x.val).1,a) ∈ (P.chart i).target := (P.chart i).map_source hi
  have c : Continuous (fun z : Coord m => ((P.chart i x.val).1,z)) :=
    continuous_const.prodMk continuous_id
  have near : ∀ᶠ z in 𝓝 a, ((P.chart i x.val).1,z) ∈ (P.chart i).target :=
    c.continuousAt.eventually ((P.chart i).open_target.eventually_mem ca)
  have sm : ∀ᶠ q in 𝓝 a, Plot P (fun z => (u z).val) q :=
    near.mono fun q hq => sliceSmooth P x i hi q hq
  have si : (u a).val ∈ (P.chart i).source := by rw [hu]; exact hi
  have sj : (T (u a)).val ∈ (P.chart j).source := by rw [hu]; exact hj
  have ht' := ht _ u a sm.self_of_nhds
  have df := ((ht'.2 j sj).differentiableAt (by simp)).hasFDerivAt
  have col (v : Coord m) : fderiv ℝ (fun z => P.chart i (u z).val) a v = (0,v) := by
    have eq : (fun z => P.chart i (u z).val) =ᶠ[𝓝 a]
        fun z => ((P.chart i x.val).1,z) :=
      near.mono fun z hz => (sliceChart P x i hi z hz).2
    have dc : HasFDerivAt (fun _ : Coord m => (P.chart i x.val).1)
        (0 : Coord m →L[ℝ] Coord n) a := by apply hasFDerivAt_const
    have ds := dc.prodMk (ContinuousLinearMap.id ℝ (Coord m)).hasFDerivAt
    exact congrArg (fun L : Coord m →L[ℝ] TotalModel n m => L v)
      (ds.congr_of_eventuallyEq eq).fderiv
  have values (v w : Coord m) :
      (M.form j (P.chart j (T x).val) (D v) (D w),
       M.form j (P.chart j (T x).val) (D v) (P.J j (P.chart j (T x).val) (D w))) =
      (M.form i (P.chart i x.val) v w,
       M.form i (P.chart i x.val) v (P.J i (P.chart i x.val) w)) := by
    have e := (h u a sm v w i j si sj).symm
    dsimp only [reading,tensor] at e
    rw [hu,col v,col w] at e
    exact e
  have hw (v w : Coord m) := congrArg Prod.fst (values v w)
  have hg (v w : Coord m) := congrArg Prod.snd (values v w)
  refine ⟨?_,complexLinear M i j _ _ ((P.chart i).map_source hi)
    ((P.chart j).map_source hj) D hw hg,hw⟩
  exact (ContinuousLinearMap.snd ℝ (Coord n) (Coord m)).hasFDerivAt.comp a df

/-- Unitary transport along a finite piecewise smooth path. -/
theorem routeUnitary (h : AssociatedKahler M d A) (H : CompleteConnection A)
    (p : Route n s t) : IsUnitary M (walk H p) :=
  unitaryOfReadings M _ (routeSmooth H p).1 (routeReadings h H p)

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport
end
