import ComplexFiberBundle.Geometry.HodgeVariation.PartialHolCenter
import ComplexFiberBundle.Geometry.HodgeVariation.JointRealHolomorphic

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open TensorJet Marked BundleTypes ProductChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P S E G ι α η κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {c : B → α → OpenPartialHomeomorph S ℂ}
    {H : Charts G Z η} {e : η}
    {D : Charts S (Fin 2 → ℝ) κ}
    {T : Parameter}
    {m : ℕ} {U : Set (Coord m)}
    {J : ι → Coord m × E → E →L[ℝ] E} {Φ : ι → Coord m × E → E →L[ℝ] Z}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [T2Space P] [SecondCountableTopology P]
    (hg : ComplexSemisimple H e) (surface : Oriented D) (h : Principal A D H)
    (hT : IsOpen T.region) {q : T.Pts → Joint F A c H e}
    (hc : Marking T D (fun t => c (q t).1))
    (hs : ChartsJoint T D (fun t => c (q t).1))
    (hol : CurveHol T (fun t => c (q t).1))
    (L : α → Curve (Coord T.dim) D)
    (hl : Realizes (T := T) L (fun t => c (q t).1))
    (hq : Marked.represents (D := T) (X := fun _ => S) F (fun _ => A)
      (fun t => c (q t).1) H e (fun t => (q t).2.val))

include hg surface h hT hc hs hol hl hq

/-- A partial function locally given by first-order complex functions
of the actual principal-bundle quotient pulls back to a holomorphic
section on an open parameter domain. -/
theorem classifying_partial {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {a : Joint F A c H e → Option V}
    (ha : ∀ y d, a y = some d →
      ∃ (W : Set (Joint F A c H e)) (f : Joint F A c H e → V),
        y ∈ W ∧ ComplexFunction W f ∧ ∀ z ∈ W, a z = some (f z)) :
    PartialHol T (a ∘ q) := by
  obtain ⟨ho,hd⟩ := classifying_holomorphic hg surface h hT hc hs hol L hl hq
  apply partialHol_of_center_derivatives hT
  intro x d hx
  obtain ⟨W,f,hw,hf,he⟩ := ha (q x) d hx
  refine ⟨f ∘ q ∘ ret x,hd hf x hw,?_⟩
  have hm : x ∈ q ⁻¹' W := hw
  filter_upwards [(ho W hf.1).eventually_mem hm] with y hy
  simpa only [Function.comp_apply,ret_val] using he (q y) hy

/-- Allow a separate, possibly singular, auxiliary parameter. A test
may locally use any ambient holomorphic function of that parameter and
a first-order complex observable on the principal-bundle quotient. -/
theorem classifying_auxiliary {Q : Parameter} {k : Q.Pts → T.Pts} (hk : ParamHol Q T k)
    {Y V : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {a : Q.Pts → Joint F A c H e → Option V}
    (ha : ∀ x y d, a x y = some d →
      ∃ (W : Set (Joint F A c H e)) (f : Joint F A c H e → Y)
          (r : Coord Q.dim × Y → V),
        y ∈ W ∧ ComplexFunction W f ∧
        (∀ᶠ z in 𝓝 (x.val,f y), DifferentiableAt ℂ r z) ∧
        ∀ᶠ z in 𝓝 x, ∀ w ∈ W, a z w = some (r (z.val,f w))) :
    PartialHol Q (fun x => a x (q (k x))) := by
  classical
  intro x d hx
  obtain ⟨W,f,r,hw,hf,dr,he⟩ := ha x (q (k x)) d hx
  let u := fun y => if y ∈ W then some (f y) else none
  have hu : PartialHol T (u ∘ q) := by
    apply classifying_partial hg surface h hT hc hs hol L hl hq
    intro y d' hy
    have hy' : y ∈ W := by
      by_contra hn
      simp [u,hn] at hy
    exact ⟨W,f,hy',hf,fun z hz => ite_eq_left hz⟩
  have hu' : (u ∘ q) (k x) = some (f (q (k x))) := ite_eq_left hw
  obtain ⟨g,dg,eg⟩ := hu.precomp hk x _ hu'
  have hm : k x ∈ q ⁻¹' W := hw
  have hv := (classifying_open hg surface h hT hc hs hol L hl hq hf.1).eventually_mem hm
  have hg : g x.val = f (q (k x)) :=
    Option.some.inj (eg.self_of_nhds.symm.trans hu')
  let i := fun z : Coord Q.dim => (z,g z)
  have di : ∀ᶠ z in 𝓝 x.val, DifferentiableAt ℂ i z :=
    dg.mono fun _ h' => differentiableAt_id.prodMk h'
  have hr : ∀ᶠ z in 𝓝 (i x.val), DifferentiableAt ℂ r z := by
    simpa only [i,hg] using dr
  refine ⟨r ∘ i,?_,?_⟩
  · filter_upwards [di,di.self_of_nhds.continuousAt.eventually hr] with y dy hy
    exact hy.comp y dy
  · have hk' : ContinuousAt k x := hk.1.continuousAt
    filter_upwards [he,eg,hk'.eventually hv] with y hy gy hy'
    have ey : (u ∘ q) (k y) = some (f (q (k y))) := ite_eq_left hy'
    have gy' : g y.val = f (q (k y)) := Option.some.inj (gy.symm.trans ey)
    simpa only [Function.comp_apply,i,gy'] using hy (q (k y)) hy'

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
