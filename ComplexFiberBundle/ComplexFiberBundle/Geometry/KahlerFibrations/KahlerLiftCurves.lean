import ComplexFiberBundle.Geometry.ParallelTransport.SmoothHorizontalTransport
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Li–Sheng, arXiv:2602.13838v3, proof of Proposition 4.10.
We use the real horizontal equation of the complex bundle and the
one-sided time derivatives of the smooth transport construction. -/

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

lemma timeZero : (0 : ℝ) ∈ timeInterval := ⟨le_rfl,zero_le_one⟩
lemma timeOne : (1 : ℝ) ∈ timeInterval := ⟨zero_le_one,le_rfl⟩
lemma timeConvex : Convex ℝ timeInterval := convex_Icc 0 1
lemma timeUnique {t : ℝ} (ht : t ∈ timeInterval) :
    UniqueDiffWithinAt ℝ timeInterval t :=
  (uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)) t ht

lemma reflected {t : ℝ} (ht : t ∈ timeInterval) : 1 - t ∈ timeInterval :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

section Calculus
variable {E F Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def direction (g : E → F) (v x : E) := fderiv ℝ g x v

lemma smoothFD {g : E → F} {x : E} (h : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fderiv ℝ g) x := by
  first
  | exact h.fderiv_right (by simp)
  | exact h.fderiv (by simp)

lemma smoothDirection {g : E → F} {x : E} (h : ContDiffAt ℝ ∞ g x) (v : E) :
    ContDiffAt ℝ ∞ (direction g v) x :=
  (smoothFD h).clm_apply contDiff_const.contDiffAt

lemma twoDirections {g : E → F} {x : E} (h : ContDiffAt ℝ ∞ g x) (v w : E) :
    direction (direction g v) w x = fderiv ℝ (fderiv ℝ g) x w v := by
  let L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have d := L.hasFDerivAt.comp x
    ((smoothFD h).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun A : E →L[ℝ] F => A w) d.fderiv

lemma timeD {g : ℝ × Q → F} {t : ℝ} {a : Q}
    (h : DifferentiableAt ℝ g (t,a)) :
    HasDerivAt (fun r => g (r,a)) (direction g (1,0) (t,a)) t := by
  have hc : HasDerivAt (fun _ : ℝ => a) 0 t := by apply hasDerivAt_const
  exact h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hc)

lemma spaceInclusion (t : ℝ) (a : Q) :
    HasFDerivAt (fun q : Q => (t,q))
      ((0 : Q →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Q)) a := by
  have h : HasFDerivAt (fun _ : Q => t) (0 : Q →L[ℝ] ℝ) a := by
    apply hasFDerivAt_const
  exact h.prodMk (ContinuousLinearMap.id ℝ Q).hasFDerivAt

lemma spaceDiff {g : ℝ × Q → F} {t : ℝ} {a : Q}
    (h : DifferentiableAt ℝ g (t,a)) :
    DifferentiableAt ℝ (fun q => g (t,q)) a :=
  (h.hasFDerivAt.comp a (spaceInclusion t a)).differentiableAt

lemma spaceD {g : ℝ × Q → F} {t : ℝ} {a : Q}
    (h : DifferentiableAt ℝ g (t,a)) (v : Q) :
    fderiv ℝ (fun q => g (t,q)) a v = direction g (0,v) (t,a) := by
  have d := h.hasFDerivAt.comp a (spaceInclusion t a)
  exact congrArg (fun A : Q →L[ℝ] F => A v) d.fderiv

lemma localTimeD {g w : ℝ → E} {D : Set ℝ} {t : ℝ} {v : E}
    (hD : IsOpen D) (ht : t ∈ D ∩ timeInterval)
    (hd : HasDerivAt w v t) (e : EqOn g w (D ∩ timeInterval)) :
    HasDerivWithinAt g v timeInterval t := by
  have he : g =ᶠ[𝓝[timeInterval] t] w := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hD.mem_nhds ht.1),
      self_mem_nhdsWithin] with r hr hs
    exact e ⟨hr,hs⟩
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq he (e ht)

lemma extensionDerivatives {g w : ℝ → E} {D : Set ℝ}
    (hD : IsOpen D) (hw : ContDiffOn ℝ ∞ w D)
    (e : EqOn g w (D ∩ timeInterval)) {t : ℝ} (ht : t ∈ D ∩ timeInterval)
    (j : ℕ) : DifferentiableWithinAt ℝ (iteratedDerivWithin j g timeInterval)
      timeInterval t := by
  have aux (k : ℕ) : ∃ u : ℝ → E,
      (∀ r ∈ D, ContDiffAt ℝ ∞ u r) ∧
      EqOn (iteratedDerivWithin k g timeInterval) u (D ∩ timeInterval) := by
    induction k with
    | zero =>
      refine ⟨w,fun r hr => hw.contDiffAt (hD.mem_nhds hr),?_⟩
      simpa only [iteratedDerivWithin_zero] using e
    | succ k ih =>
      obtain ⟨u,hu,eu⟩ := ih
      refine ⟨direction u 1,fun r hr => smoothDirection (hu r hr) 1,?_⟩
      rw [iteratedDerivWithin_succ]
      intro r hr
      have d : HasDerivAt u (direction u 1 r) r :=
        ((hu r hr.1).differentiableAt (by simp)).hasFDerivAt.hasDerivAt
      exact (localTimeD hD hr d eu).derivWithin (timeUnique hr.2)
  obtain ⟨u,hu,eu⟩ := aux j
  have d : HasDerivAt u (direction u 1 t) t :=
    ((hu t ht.1).differentiableAt (by simp)).hasFDerivAt.hasDerivAt
  exact (localTimeD hD ht d eu).differentiableWithinAt

lemma flipDerivative {g : ℝ → E} {t : ℝ} {v : E}
    (h : HasDerivWithinAt g v timeInterval (1-t)) :
    HasDerivWithinAt (fun r => g (1-r)) (-v) timeInterval t := by
  have d : HasDerivWithinAt (fun r : ℝ => 1-r) (-1) timeInterval t :=
    ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt
  have m : MapsTo (fun r : ℝ => 1-r) timeInterval timeInterval :=
    fun _ hr => reflected hr
  simpa only [Function.comp_def,neg_smul,one_smul] using h.scomp t d m

/-- Mixed derivatives give the vertical variational equation. -/
lemma variation {G : ℝ × Q → E} {V : E → E} {r : ℝ} {a : Q}
    (hg : ContDiffAt ℝ ∞ G (r,a)) (hv : DifferentiableAt ℝ V (G (r,a)))
    (eq : ∀ᶠ q in 𝓝 a, direction G (1,0) (r,q) = V (G (r,q))) (v : Q) :
    HasDerivAt (fun t => direction G (0,v) (t,a))
      (fderiv ℝ V (G (r,a)) (direction G (0,v) (r,a))) r := by
  have dg := hg.differentiableAt (by simp)
  have dc := hv.hasFDerivAt.comp a (spaceDiff dg).hasFDerivAt
  have he : fderiv ℝ (fun q => direction G (1,0) (r,q)) a v =
      fderiv ℝ V (G (r,a)) (direction G (0,v) (r,a)) := by
    rw [(dc.congr_of_eventuallyEq eq).fderiv,ContinuousLinearMap.comp_apply,spaceD dg]
  rw [spaceD ((smoothDirection hg (1,0)).differentiableAt (by simp))] at he
  have comm : direction (direction G (0,v)) (1,0) (r,a) =
      direction (direction G (1,0)) (0,v) (r,a) := by
    rw [twoDirections hg,twoDirections hg]
    exact hg.isSymmSndFDerivAt (by simp) _ _
  rw [← he,← comm]
  exact timeD ((smoothDirection hg (0,v)).differentiableAt (by simp))
end Calculus

section Paths
variable {n : ℕ} {S : Type u} [TopologicalSpace S] [ChartedSpace (Coord n) S]

structure Leg (n : ℕ) {S : Type u} [TopologicalSpace S]
    [ChartedSpace (Coord n) S] (s t : S) where
  curve : ℝ → S
  smooth : SmoothBundlePath n curve
  start : curve 0 = s
  finish : curve 1 = t

/-- A finite concatenation of smooth paths, with matching endpoints. -/
inductive Route (n : ℕ) {S : Type u} [TopologicalSpace S]
    [ChartedSpace (Coord n) S] : S → S → Type u
  | atom {s t : S} (p : Leg n s t) : Route n s t
  | append {s t u : S} (p : Route n s t) (q : Route n t u) : Route n s u

def speed (n : ℕ) {S : Type u} [TopologicalSpace S] [ChartedSpace (Coord n) S]
    (g : ℝ → S) (i : S) (t : ℝ) :=
  derivWithin (fun r => chartAt (Coord n) i (g r)) timeInterval t

variable {s t : S}

def Leg.reverse (p : Leg n s t) : Leg n t s where
  curve r := p.curve (1-r)
  start := by simpa only [sub_zero] using p.finish
  finish := by simpa only [sub_self] using p.start
  smooth := by
    have h : ContDiff ℝ ∞ (fun r : ℝ => 1-r) := contDiff_const.sub contDiff_id
    refine ⟨p.smooth.1.comp h.continuous.continuousOn (fun _ hr => reflected hr),?_⟩
    intro i r hr hi
    obtain ⟨D,w,hD,hd,hw,e⟩ := p.smooth.2 i (1-r) (reflected hr) hi
    exact ⟨(fun q : ℝ => 1-q) ⁻¹' D,fun q => w (1-q),hD.preimage h.continuous,
      hd,hw.comp h.contDiffOn (fun _ hq => hq),fun _ hq => e ⟨hq.1,reflected hq.2⟩⟩

lemma Leg.reverse_reverse (p : Leg n s t) : p.reverse.reverse = p := by
  have extCurve (b d : Leg n s t) (h : b.curve = d.curve) : b = d := by
    cases b with
    | mk g a b c =>
      cases d with
      | mk k x y z =>
        change g = k at h
        subst k
        rfl
  apply extCurve
  funext r
  exact congrArg p.curve (sub_sub_cancel (1 : ℝ) r)

lemma reverseSpeed (p : Leg n s t) (i : S) {r : ℝ} (hr : r ∈ timeInterval)
    (hi : p.curve (1-r) ∈ (chartAt (Coord n) i).source) :
    speed n p.reverse.curve i r = -speed n p.curve i (1-r) := by
  obtain ⟨D,w,hD,hd,hw,e⟩ := p.smooth.2 i (1-r) (reflected hr) hi
  have d := localTimeD hD ⟨hd,reflected hr⟩
    ((hw.contDiffAt (hD.mem_nhds hd)).differentiableAt (by simp)).hasDerivAt e
  have h : speed n p.curve i (1-r) = deriv w (1-r) :=
    d.derivWithin (timeUnique (reflected hr))
  rw [h]
  exact (flipDerivative d).derivWithin (timeUnique hr)

/-- Local smooth extensions of the path coordinates with a finite-dimensional
parameter. No lifted trajectories occur in this condition. -/
def Family (n : ℕ) {S : Type u} [TopologicalSpace S] [ChartedSpace (Coord n) S]
    {Q : Type} (θ : Q → Coord n) (g : Q → ℝ → S) (a : Q) : Prop :=
  ∀ p ∈ timeInterval, ∀ i : S, g a p ∈ (chartAt (Coord n) i).source →
    ∃ (D : Set ℝ) (R : Set (Coord n)) (G : ℝ × Coord n → Coord n),
      IsOpen D ∧ p ∈ D ∧ IsOpen R ∧ θ a ∈ R ∧ ContDiffOn ℝ ∞ G (D ×ˢ R) ∧
      ∀ q, θ q ∈ R → EqOn (fun r => chartAt (Coord n) i (g q r))
        (fun r => G (r,θ q)) (D ∩ timeInterval)

lemma fixedFamily {Q : Type} {g : ℝ → S} (hg : SmoothBundlePath n g) (a : Q) :
    Family n (fun _ : Q => 0) (fun _ => g) a := by
  intro p hp i hi
  obtain ⟨D,w,hD,hd,hw,e⟩ := hg.2 i p hp hi
  exact ⟨D,univ,fun z => w z.1,hD,hd,isOpen_univ,mem_univ _,
    hw.comp contDiff_fst.contDiffOn (fun _ h => h.1),fun _ _ => e⟩

lemma reverseFamily {Q : Type} {θ : Q → Coord n} {g : Q → ℝ → S} {a : Q}
    (h : Family n θ g a) : Family n θ (fun q r => g q (1-r)) a := by
  intro p hp i hi
  obtain ⟨D,R,G,hD,hd,hR,hr,hG,e⟩ := h (1-p) (reflected hp) i hi
  have k : ContDiff ℝ ∞ (fun z : ℝ × Coord n => (1-z.1,z.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨(fun r : ℝ => 1-r) ⁻¹' D,R,fun z => G (1-z.1,z.2),
    hD.preimage (continuous_const.sub continuous_id),hd,hR,hr,
    hG.comp k.contDiffOn (fun _ hz => ⟨hz.1,hz.2⟩),?_⟩
  intro q hq r hrr
  exact e q hq ⟨hrr.1,reflected hrr.2⟩
end Paths

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f} {A : OneZeroConnection P}

def realCoefficient (A : OneZeroConnection P) (i : S × Y)
    (w : TotalModel n m × Coord n) : TotalModel n m :=
  A.coeff i w.1 (w.2,star w.2)

def field (A : OneZeroConnection P) (i : S × Y) (b : Coord n)
    (z : TotalModel n m) := realCoefficient A i (z,b)

lemma realCoefficientSmooth (A : OneZeroConnection P) (i : S × Y)
    (z : TotalModel n m) (hz : z ∈ (P.chart i).target) (b : Coord n) :
    ContDiffAt ℝ ∞ (realCoefficient A i) (z,b) := by
  have ha : ContDiffAt ℝ ∞ (A.coeff i) z := by
    have h := A.smooth i _ ((P.chart i).map_target hz)
    rw [(P.chart i).right_inv hz] at h
    exact h
  have hm : ContDiffAt ℝ ∞ (fun w : TotalModel n m × Coord n => A.coeff i w.1)
      (z,b) := ha.comp _ contDiff_fst.contDiffAt
  let C : Coord n →ₗ[ℝ] Coord n :=
    { toFun := star
      map_add' := fun x y => star_add x y
      map_smul' := by
        intro r x
        change star (r • x) = r • star x
        rw [star_smul,star_trivial] }
  have cs : ContDiff ℝ ∞ (fun x : Coord n => star x) :=
    C.toContinuousLinearMap.contDiff
  have hv : ContDiffAt ℝ ∞ (fun w : TotalModel n m × Coord n => (w.2,star w.2))
      (z,b) := (contDiff_snd.prodMk (cs.comp contDiff_snd)).contDiffAt
  first
  | exact hm.clm_apply hv
  | let R : ((Coord n × Coord n) →L[ℂ] TotalModel n m) →ₗ[ℝ]
        ((Coord n × Coord n) →L[ℝ] TotalModel n m) :=
      { toFun := fun L => L.restrictScalars ℝ
        map_add' := by intro L M; apply ContinuousLinearMap.ext; intro v; rfl
        map_smul' := by intro r L; apply ContinuousLinearMap.ext; intro v; rfl }
    have hR : ContDiff ℝ ∞ R := by
      first
      | exact R.toContinuousLinearMap.contDiff
      | exact (R.mkContinuous 1 (by intro L; rw [one_mul]; exact le_rfl)).contDiff
    exact (hR.contDiffAt.comp (z,b) hm).clm_apply hv

lemma fieldSmooth (A : OneZeroConnection P) (i : S × Y) (b : Coord n)
    {z : TotalModel n m} (hz : z ∈ (P.chart i).target) :
    ContDiffAt ℝ ∞ (field A i b) z :=
  (realCoefficientSmooth A i z hz b).comp z
    (contDiff_id.contDiffAt.prodMk contDiff_const.contDiffAt)

abbrev Lifts (A : OneZeroConnection P) (g : ℝ → S) (c : ℝ → X) :=
  IsHorizontalOn A g timeInterval c

variable {g : ℝ → S} {c : ℝ → X}

lemma liftCont (h : Lifts A g c) : ContinuousOn c timeInterval :=
  ((horizontal_iff_coordinateODE P A g timeInterval c).mp h).1

lemma liftBase (h : Lifts A g c) (r : ℝ) (hr : r ∈ timeInterval) : f (c r) = g r :=
  (((horizontal_iff_coordinateODE P A g timeInterval c).mp h).2 r hr).1

lemma liftODE (h : Lifts A g c) (r : ℝ) (hr : r ∈ timeInterval)
    (i : S × Y) (hi : c r ∈ (P.chart i).source) :
    HasDerivWithinAt (fun t => P.chart i (c t))
      (field A i (speed n g i.1 r) (P.chart i (c r))) timeInterval r :=
  (((horizontal_iff_coordinateODE P A g timeInterval c).mp h).2 r hr).2 i hi

lemma reverseLift {s t : S} (p : Leg n s t) (h : Lifts A p.curve c) :
    Lifts A p.reverse.curve (fun r => c (1-r)) := by
  apply (horizontal_iff_coordinateODE P A _ _ _).mpr
  refine ⟨(liftCont h).comp (continuous_const.sub continuous_id).continuousOn
    (fun _ hr => reflected hr),?_⟩
  intro r hr
  refine ⟨liftBase h _ (reflected hr),?_⟩
  intro i hi
  have hb : p.curve (1-r) ∈ (chartAt (Coord n) i.1).source := by
    rw [← liftBase h _ (reflected hr)]
    exact P.inBase i _ hi
  change HasDerivWithinAt (fun q => P.chart i (c (1-q)))
    (field A i (speed n p.reverse.curve i.1 r) (P.chart i (c (1-r)))) timeInterval r
  have neg (v : Coord n) (z : TotalModel n m) : field A i (-v) z = -field A i v z := by
    change A.coeff i z (-v,star (-v)) = -A.coeff i z (v,star v)
    rw [star_neg]
    exact map_neg (A.coeff i z) (v,star v)
  rw [reverseSpeed p i.1 hr hb,neg]
  exact flipDerivative (liftODE h _ (reflected hr) i hi)

/-- Completeness is used only for existence of individual trajectories. -/
theorem existsLift (H : CompleteConnection A) {s t : S} (p : Leg n s t)
    (x : FiberAt f s) : ∃ c : ℝ → X, c 0 = x.val ∧ Lifts A p.curve c := by
  have hd : ∀ i : S, ∀ r ∈ timeInterval,
      p.curve r ∈ (chartAt (Coord n) i).source → ∀ j : ℕ,
      DifferentiableWithinAt ℝ (iteratedDerivWithin j
        (fun u => chartAt (Coord n) i (p.curve u)) timeInterval) timeInterval r := by
    intro i r hr hi j
    obtain ⟨D,w,hD,hm,hw,e⟩ := p.smooth.2 i r hr hi
    exact extensionDerivatives hD hw e ⟨hm,hr⟩ j
  obtain ⟨c,hx,hc,eq⟩ := (completeConnection_iff_coordinateLifts P A).mp H
    p.curve p.smooth.1 hd x.val (x.property.trans p.start.symm)
  refine ⟨c,hx,(horizontal_iff_coordinateODE P A _ _ _).mpr ⟨hc,?_⟩⟩
  intro r hr
  exact ⟨(eq r hr).1,fun i hi => ((eq r hr).2 i hi).2⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport
end
