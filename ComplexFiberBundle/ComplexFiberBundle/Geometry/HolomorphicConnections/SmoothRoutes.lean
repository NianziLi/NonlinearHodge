import ComplexFiberBundle.Geometry.HolomorphicConnections.ClosedPathCompleteness
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.NormNum

/-!
Li–Sheng, arXiv:2602.13838v3, Proposition 2.24, converse.
Smoothly concatenate paths using constant portions at the join. The same
operation on lifts satisfies the horizontal equation by the real chain rule.
Uniqueness consequently identifies compositions and inverses of transports.
-/

open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval velocity)
open ComplexFiberBundle.Geometry.ParallelTransport

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.Radial
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
universe u

structure Route (n : ℕ) {S : Type u} [TopologicalSpace S] [ChartedSpace (Coord n) S]
    (a b : S) where
  path : ℝ → S
  smooth : SmoothBundlePath n path
  initial : path 0 = a
  terminal : path 1 = b

private def lead (t : ℝ) := Real.smoothTransition (3*t)
private def trail (t : ℝ) := Real.smoothTransition (3*t-2)

def reverseTime (t : ℝ) := 1-t

lemma reverseSmooth : ContDiff ℝ ∞ reverseTime := contDiff_const.sub contDiff_id

lemma reverseMaps : MapsTo reverseTime timeInterval timeInterval := by
  intro t ht
  exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

private lemma leadSmooth : ContDiff ℝ ∞ lead :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private lemma trailSmooth : ContDiff ℝ ∞ trail :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma leadMaps : MapsTo lead timeInterval timeInterval := by
  intro t _
  exact ⟨by apply Real.smoothTransition.nonneg,by apply Real.smoothTransition.le_one⟩

private lemma trailMaps : MapsTo trail timeInterval timeInterval := by
  intro t _
  exact ⟨by apply Real.smoothTransition.nonneg,by apply Real.smoothTransition.le_one⟩

private def splice {Z : Type*} (p q : ℝ → Z) (t : ℝ) :=
  if t ≤ 1/2 then p (lead t) else q (trail t)

private lemma spliceZero {Z : Type*} (p q : ℝ → Z) : splice p q 0 = p 0 := by
  have h : lead 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  rw [splice,if_pos (by norm_num),h]

private lemma spliceOne {Z : Type*} (p q : ℝ → Z) : splice p q 1 = q 1 := by
  have h : trail 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  rw [splice,if_neg (by norm_num),h]

private lemma spliceLeft {Z : Type*} {p q : ℝ → Z} (h : p 1 = q 0) :
    EqOn (splice p q) (fun t => p (lead t)) (Iio (2/3 : ℝ)) := by
  intro t ht
  change t < 2/3 at ht
  change splice p q t = p (lead t)
  unfold splice
  split_ifs with he
  · rfl
  · have hl : lead t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hr : trail t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hl,hr,h]

private lemma spliceRight {Z : Type*} {p q : ℝ → Z} (h : p 1 = q 0) :
    EqOn (splice p q) (fun t => q (trail t)) (Ioi (1/3 : ℝ)) := by
  intro t ht
  change 1/3 < t at ht
  change splice p q t = q (trail t)
  unfold splice
  split_ifs with he
  · have hl : lead t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hr : trail t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hl,hr,h]
  · rfl

private lemma localContinuous {Z : Type*} [TopologicalSpace Z]
    {p q : ℝ → Z} {k : ℝ → ℝ} {D : Set ℝ} {t : ℝ}
    (ht : t ∈ timeInterval) (hp : ContinuousOn p timeInterval)
    (hk : ContDiff ℝ ∞ k) (hm : MapsTo k timeInterval timeInterval)
    (ho : IsOpen D) (htD : t ∈ D) (he : EqOn q (fun s => p (k s)) D) :
    ContinuousWithinAt q timeInterval t := by
  have h : ContinuousWithinAt (fun s => p (k s)) timeInterval t :=
    (hp.comp hk.continuous.continuousOn hm) t ht
  have h' : (fun s => p (k s)) =ᶠ[𝓝[timeInterval] t] q := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds htD)] with s hs
    exact (he hs).symm
  change Tendsto q (𝓝[timeInterval] t) (𝓝 (q t))
  rw [he htD]
  exact Tendsto.congr' h' h

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}
  {a b d : S}

private lemma localPath (δ : ℝ → S)
    (h : ∀ t ∈ timeInterval, ∃ (γ : ℝ → S) (k : ℝ → ℝ) (D : Set ℝ),
      SmoothBundlePath n γ ∧ ContDiff ℝ ∞ k ∧ MapsTo k timeInterval timeInterval ∧
      IsOpen D ∧ t ∈ D ∧ EqOn δ (fun s => γ (k s)) D) : SmoothBundlePath n δ := by
  constructor
  · intro t ht
    obtain ⟨γ,k,D,hg,hk,hm,ho,htD,he⟩ := h t ht
    exact localContinuous ht hg.1 hk hm ho htD he
  intro x t ht hx
  obtain ⟨γ,k,D,hg,hk,hm,ho,htD,he⟩ := h t ht
  rw [he htD] at hx
  obtain ⟨V,σ,hV,hkV,hσ,hσe⟩ := hg.2 x (k t) (hm ht) hx
  refine ⟨D ∩ k ⁻¹' V,fun s => σ (k s),ho.inter (hV.preimage hk.continuous),
    ⟨htD,hkV⟩,hσ.comp hk.contDiffOn (fun _ hs => hs.2),?_⟩
  intro s hs
  change chartAt (Coord n) x (δ s) = σ (k s)
  rw [he hs.1.1]
  exact hσe ⟨hs.1.2,hm hs.2⟩

def Route.reverse (g : Route n a b) : Route n b a where
  path t := g.path (reverseTime t)
  smooth := localPath _ (fun _ _ => ⟨g.path,reverseTime,univ,g.smooth,
    reverseSmooth,reverseMaps,isOpen_univ,mem_univ _,fun _ _ => rfl⟩)
  initial := by simpa [reverseTime] using g.terminal
  terminal := by simpa [reverseTime] using g.initial

def Route.chain (g : Route n a b) (h : Route n b d) : Route n a d where
  path := splice g.path h.path
  smooth := by
    apply localPath
    intro t _
    have he := g.terminal.trans h.initial.symm
    by_cases ht : t < 2/3
    · exact ⟨g.path,lead,Iio (2/3),g.smooth,leadSmooth,leadMaps,isOpen_Iio,
        ht,spliceLeft he⟩
    · exact ⟨h.path,trail,Ioi (1/3),h.smooth,trailSmooth,trailMaps,isOpen_Ioi,
        show 1/3 < t by linarith,spliceRight he⟩
  initial := (spliceZero _ _).trans g.initial
  terminal := (spliceOne _ _).trans h.terminal

lemma Route.reverse_reverse (g : Route n a b) : g.reverse.reverse = g := by
  have ext : ∀ p q : Route n a b, p.path = q.path → p = q := by
    rintro ⟨p,hp,hp0,hp1⟩ ⟨q,hq,hq0,hq1⟩ he
    change p = q at he
    subst q
    rfl
  apply ext
  funext t
  change g.path (1-(1-t)) = g.path t
  rw [sub_sub_cancel]

private lemma localHorizontal (R : RealSplitting P) (δ : ℝ → S) (w : ℝ → X)
    (h : ∀ t ∈ timeInterval, ∃ (γ : ℝ → S) (c : ℝ → X) (k : ℝ → ℝ) (D : Set ℝ),
      SmoothBundlePath n γ ∧ HorizontalOn R γ timeInterval c ∧ ContDiff ℝ ∞ k ∧
      MapsTo k timeInterval timeInterval ∧ IsOpen D ∧ t ∈ D ∧
      EqOn δ (fun s => γ (k s)) D ∧ EqOn w (fun s => c (k s)) D) :
    HorizontalOn R δ timeInterval w := by
  constructor
  · intro t ht
    obtain ⟨γ,c,k,D,_,hc,hk,hm,ho,htD,_,he⟩ := h t ht
    exact localContinuous ht hc.1 hk hm ho htD he
  intro t ht
  obtain ⟨γ,c,k,D,hg,hc,hk,hm,ho,htD,he,hc'⟩ := h t ht
  have hp := (hc.2 (k t) (hm ht)).1
  have hw : w t = c (k t) := hc' htD
  refine ⟨(congrArg f hw).trans (hp.trans (he htD).symm),?_⟩
  intro i hi
  have hi' : c (k t) ∈ (P.chart i).source := by rw [← hw]; exact hi
  have hb : γ (k t) ∈ (chartAt (Coord n) i.1).source := by
    rw [← hp]
    exact inBaseChart P i _ hi'
  have hv : velocity (fun s => chartAt (Coord n) i.1 (δ s)) t =
      deriv k t • velocity (fun s => chartAt (Coord n) i.1 (γ s)) (k t) := by
    apply velocityChange ht hk hm ((pathTests hg).2 i.1 _ (hm ht) hb)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds htD)] with s hs
    exact congrArg (chartAt (Coord n) i.1) (he hs)
  have hd := ((hc.2 (k t) (hm ht)).2 i hi').scomp t
    (hk.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt hm
  change HasDerivWithinAt (fun s => P.chart i (w s))
    (R.lift i (P.chart i (w t)) (velocity (fun s => chartAt (Coord n) i.1 (δ s)) t))
    timeInterval t
  rw [hw,hv,map_smul]
  apply changeDerivative ht hd
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds htD)] with s hs
  change P.chart i (w s) = P.chart i (c (k s))
  rw [hc' hs]

def stopTime : TransportTime := ⟨1,oneTime⟩

/-- Endpoint transport on the actual level sets, including the endpoint
identifications in a route. -/
def endpoint (A : OneZeroConnection P) (hc : CompleteConnection A)
    (g : Route n a b) (x : FiberAt f a) : FiberAt f b :=
  let y := Intrinsic.transport A hc g.path g.smooth Intrinsic.start stopTime
    ⟨x.val,x.property.trans g.initial.symm⟩
  ⟨y.val,y.property.trans g.terminal⟩

lemma endpointLift (A : OneZeroConnection P) (hc : CompleteConnection A)
    (g : Route n a b) (x : FiberAt f a) :
    ∃ c : ℝ → X, c 0 = x.val ∧ HorizontalOn A.toReal g.path timeInterval c ∧
      c 1 = (endpoint A hc g x).val := by
  rcases g with ⟨γ,hg,h0,h1⟩
  subst a
  subst b
  obtain ⟨c,h₀,h₂,h₃,h₄⟩ := (Classical.choose_spec
    (smoothHorizontalTransport P A hc γ hg)).1 Intrinsic.start x
  exact ⟨c,h₀,(horizontal_iff A γ timeInterval c).mp h₃,(h₄ stopTime).symm⟩

theorem endpointValue (A : OneZeroConnection P) (hc : CompleteConnection A)
    (g : Route n a b) (x : FiberAt f a) (c : ℝ → X) (h0 : c 0 = x.val)
    (hh : HorizontalOn A.toReal g.path timeInterval c) :
    (endpoint A hc g x).val = c 1 := by
  obtain ⟨d,hd0,hd,hd1⟩ := endpointLift A hc g x
  have he := uniqueOnInterval g.smooth.smoothBase
    (Subset.rfl : timeInterval ⊆ timeInterval) (convex_Icc 0 1) hd hh zeroTime
    (hd0.trans h0.symm)
  exact hd1.symm.trans (he oneTime)

lemma endpointReverse (A : OneZeroConnection P) (hc : CompleteConnection A)
    (g : Route n a b) (x : FiberAt f a) :
    endpoint A hc g.reverse (endpoint A hc g x) = x := by
  obtain ⟨c,h0,hh,h1⟩ := endpointLift A hc g x
  have hr : HorizontalOn A.toReal g.reverse.path timeInterval
      (fun t => c (reverseTime t)) :=
    localHorizontal _ _ _ (fun _ _ => ⟨g.path,c,reverseTime,univ,g.smooth,hh,
      reverseSmooth,reverseMaps,isOpen_univ,mem_univ _,fun _ _ => rfl,fun _ _ => rfl⟩)
  apply Subtype.ext
  have h := endpointValue A hc g.reverse (endpoint A hc g x) _
    (by simpa [reverseTime] using h1) hr
  simpa [reverseTime,h0] using h

/-- Traversing both paths with stationary joins gives their composite
endpoint transport, with no flatness hypothesis. -/
theorem endpointChain (A : OneZeroConnection P) (hc : CompleteConnection A)
    (g : Route n a b) (h : Route n b d) (x : FiberAt f a) :
    endpoint A hc (g.chain h) x = endpoint A hc h (endpoint A hc g x) := by
  obtain ⟨c,hc0,hc',hc1⟩ := endpointLift A hc g x
  obtain ⟨w,hw0,hw,hw1⟩ := endpointLift A hc h (endpoint A hc g x)
  have hb := g.terminal.trans h.initial.symm
  have hx := hc1.trans hw0.symm
  have hh : HorizontalOn A.toReal (g.chain h).path timeInterval (splice c w) := by
    apply localHorizontal
    intro t _
    by_cases ht : t < 2/3
    · exact ⟨g.path,c,lead,Iio (2/3),g.smooth,hc',leadSmooth,leadMaps,
        isOpen_Iio,ht,spliceLeft hb,spliceLeft hx⟩
    · exact ⟨h.path,w,trail,Ioi (1/3),h.smooth,hw,trailSmooth,trailMaps,
        isOpen_Ioi,show 1/3 < t by linarith,spliceRight hb,spliceRight hx⟩
  apply Subtype.ext
  exact (endpointValue A hc (g.chain h) x _ ((spliceZero _ _).trans hc0) hh).trans
    ((spliceOne _ _).trans hw1)

def endpointEquiv (A : OneZeroConnection P) (hc : CompleteConnection A)
    (g : Route n a b) : FiberAt f a ≃ FiberAt f b where
  toFun := endpoint A hc g
  invFun := endpoint A hc g.reverse
  left_inv := endpointReverse A hc g
  right_inv := by
    intro y
    have h := endpointReverse A hc g.reverse y
    rw [Route.reverse_reverse] at h
    exact h

theorem endpointBiholomorphic (A : OneZeroConnection P) (hc : CompleteConnection A)
    (hA : Intrinsic.Lifting A (-(Intrinsic.j0 n)) ∧
      Intrinsic.Lifting A (Intrinsic.j0 n)) (g : Route n a b) :
    Intrinsic.FiberBiholomorphic P (endpoint A hc g) := by
  rcases g with ⟨γ,hg,h0,h1⟩
  subst a
  subst b
  exact (Intrinsic.transport_iff A hc).mp hA γ hg stopTime

end
end ComplexFiberBundle.Geometry.HolomorphicConnections.Radial
