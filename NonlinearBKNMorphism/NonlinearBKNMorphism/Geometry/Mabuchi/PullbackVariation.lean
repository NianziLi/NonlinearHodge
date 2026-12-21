import NonlinearBKNMorphism.Geometry.Mabuchi.HomogeneousTangents
import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerMeasure
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Li–Sheng, Proposition 5.27. The action on forms is inverse
pullback. We differentiate the actual coefficients in the parametrized
charts of NormalizedMabuchiPullback. The mixed derivatives in the two
covariant arguments give the Cartan formula for a closed two-form. -/

noncomputable section

open Filter Set
open scoped Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Orbit

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

section Calculus

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma lineD (z v : V) : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z

private lemma chainD {f : V → W} {x v : V} {c : ℝ → V}
    (hf : DifferentiableAt ℝ f x) (hc : HasDerivAt c v 0) (h0 : c 0 = x) :
    HasDerivAt (fun t => f (c t)) (fderiv ℝ f x v) 0 := by
  have h : HasFDerivAt f (fderiv ℝ f x) (c 0) := by rw [h0]; exact hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 hc

private lemma appD {A : ℝ → V →L[ℝ] W} {B : V →L[ℝ] W}
    {u : ℝ → V} {v : V} (h : HasDerivAt A B 0) (hu : HasDerivAt u v 0) :
    HasDerivAt (fun t => A t (u t)) (B (u 0) + A 0 v) 0 := by
  first
  | simpa only [add_comm] using h.clm_apply hu
  | simpa [add_comm] using (h.hasFDerivAt.clm_apply hu.hasFDerivAt).hasDerivAt

private lemma fixedD {A : ℝ → V →L[ℝ] W} {B : V →L[ℝ] W}
    (h : HasDerivAt A B 0) (v : V) : HasDerivAt (fun t => A t v) (B v) 0 := by
  simpa only [map_zero,add_zero] using appD h (hasDerivAt_const (0 : ℝ) v)

private lemma line_event {z : V} {p : V → Prop} (h : ∀ᶠ y in 𝓝 z, p y) (v : V) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p (z + t • v) := by
  have ht : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    simpa only [ContinuousAt,zero_smul,add_zero] using (lineD z v).continuousAt
  exact ht.eventually h

private lemma skew (A : V →L[ℝ] V →L[ℝ] ℝ) (h : ∀ a, A a a = 0) (a b : V) :
    A a b + A b a = 0 := by
  simpa only [map_add,ContinuousLinearMap.add_apply,h,zero_add,add_zero,add_comm]
    using h (a+b)

private lemma alongD {f : V → W} {x : V} (hf : DifferentiableAt ℝ f x) (v : V) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 :=
  chainD (f := f) (x := x) (v := v) (c := fun t : ℝ => x+t • v)
    hf (lineD x v) (by simp only [zero_smul,add_zero])

private lemma cartan_algebra {r s x y z w t p q : ℝ}
    (h₁ : x + y = -p / 2) (h₂ : z + w = -q / 2)
    (h₃ : r + s + z = 0) (h₄ : s + x = 0) (h₅ : w + t = 0) :
    r + y + t = (q - p) / 2 := by
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Calculus

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ContDiff in
private lemma cartan {A : Coord n → Bilinear n} {p : Coord n → ℝ}
    {f : E × Coord n → Coord n} {z : Coord n} (X : E)
    (ha : DifferentiableAt ℝ A z) (hf : ContDiffAt ℝ ∞ f (0,z))
    (hp : DifferentiableAt ℝ (fderiv ℝ p) z)
    (h0 : ∀ᶠ y in 𝓝 z, f (0,y) = y)
    (halt : ∀ᶠ y in 𝓝 z, ∀ v, A y v v = 0)
    (hclosed : ∀ a b c, fderiv ℝ A z a b c + fderiv ℝ A z b c a +
      fderiv ℝ A z c a b = 0)
    (hi : ∀ᶠ y in 𝓝 z, ∀ v, A y (fderiv ℝ f (0,y) (X,0)) v =
      -fderiv ℝ p y (Complex.I • v) / 2) (a b : Coord n) :
    HasDerivAt (fun t : ℝ => A (f (t • X,z))
      (fderiv ℝ f (t • X,z) (0,a)) (fderiv ℝ f (t • X,z) (0,b)))
      ((fderiv ℝ (fderiv ℝ p) z b (Complex.I • a) -
        fderiv ℝ (fderiv ℝ p) z a (Complex.I • b)) / 2) 0 := by
  let W := fun y => fderiv ℝ f (0,y) (X,0)
  let D := fun v => fderiv ℝ (fderiv ℝ f) (0,z) (0,v) (X,0)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) (0,z) :=
    (show ContDiffAt ℝ ∞ (fderiv ℝ f) (0,z) from hf.fderiv_right (by simp)).differentiableAt
      (by simp)
  have hs := hf.isSymmSndFDerivAt (by simp)
  have ht : HasDerivAt (fun t : ℝ => (t • X,z)) (X,0) 0 := by
    have hx : HasDerivAt (fun t : ℝ => t • X) X 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const X
    exact LieChart.pair_speed hx (hasDerivAt_const (0 : ℝ) z)
  have hv (v : Coord n) : HasDerivAt (fun t : ℝ => ((0 : E),z+t • v)) (0,v) 0 :=
    LieChart.pair_speed (hasDerivAt_const (0 : ℝ) (0 : E)) (lineD z v)
  have hw (v : Coord n) : HasDerivAt (fun t : ℝ => W (z+t • v)) (D v) 0 :=
    fixedD (chainD hfd (hv v) (by simp)) (X,0)
  have hm (v : Coord n) : HasDerivAt
      (fun t : ℝ => fderiv ℝ f (t • X,z) (0,v)) (D v) 0 := by
    have h := fixedD (chainD hfd ht (by simp)) (0,v)
    rw [hs (X,0) (0,v)] at h
    exact h
  have hj (v : Coord n) : fderiv ℝ f (0,z) (0,v) = v := by
    have h := chainD (hf.differentiableAt (by simp)) (hv v) (by simp)
    exact h.unique ((lineD z v).congr_of_eventuallyEq (line_event h0 v))
  have hcontract (u v : Coord n) :
      fderiv ℝ A z u (W z) v + A z (D u) v =
        -fderiv ℝ (fderiv ℝ p) z u (Complex.I • v) / 2 := by
    have hA := alongD (f := A) (x := z) ha u
    have hL := appD (V := Coord n) (W := Coord n →L[ℝ] ℝ) hA (hw u)
    have hl := fixedD (V := Coord n) (W := ℝ) hL v
    have hP := alongD (f := fderiv ℝ p) (x := z) hp u
    have hR := fixedD (V := Coord n) (W := ℝ) hP (Complex.I • v)
    have hr := hR.neg.div_const (2 : ℝ)
    have he : (fun t : ℝ => A (z+t • u) (W (z+t • u)) v) =ᶠ[𝓝 0]
        (fun t => -fderiv ℝ p (z+t • u) (Complex.I • v) / 2) := by
      filter_upwards [line_event hi u] with t ht'
      exact ht' v
    have h := hl.unique (hr.congr_of_eventuallyEq he)
    simpa only [zero_smul,add_zero,ContinuousLinearMap.add_apply] using h
  have hda (u v : Coord n) : fderiv ℝ A z u v v = 0 := by
    have hA := alongD (f := A) (x := z) ha u
    have h₁ := fixedD (V := Coord n) (W := Coord n →L[ℝ] ℝ) hA v
    have h := fixedD (V := Coord n) (W := ℝ) h₁ v
    apply h.unique
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [line_event halt u] with t ht'
    exact ht' v
  have heq : fderiv ℝ A z (W z) a b + A z (D a) b + A z a (D b) =
      (fderiv ℝ (fderiv ℝ p) z b (Complex.I • a) -
        fderiv ℝ (fderiv ℝ p) z a (Complex.I • b)) / 2 := by
    exact cartan_algebra (hcontract a b) (hcontract b a) (hclosed (W z) a b)
      (skew (fderiv ℝ A z a) (hda a) b (W z))
      (skew (A z) halt.self_of_nhds (D b) a)
  have hbase := chainD (f := f) (x := ((0 : E),z)) (v := (X,0))
    (c := fun t : ℝ => (t • X,z)) (hf.differentiableAt (by simp)) ht
    (by simp only [zero_smul])
  have hbase0 : f ((0 : ℝ) • X,z) = z := by rw [zero_smul]; exact h0.self_of_nhds
  have hpath := chainD (f := A) (x := z) (v := W z)
    (c := fun t : ℝ => f (t • X,z)) ha hbase hbase0
  have hleft := appD (V := Coord n) (W := Coord n →L[ℝ] ℝ) hpath (hm a)
  have h := appD (V := Coord n) (W := ℝ) hleft (hm b)
  rw [← heq]
  simpa only [zero_smul,h0.self_of_nhds,hj,ContinuousLinearMap.add_apply,W] using h

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
variable {P : LieChart G E}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
    [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y]

open LieChart

def actionCoordinate (P : LieChart G E) (f : G → Bihol n Y) (c : Patch n Y)
    (p : E × Coord n) : Coord n := recover c ((f (P.e.symm p.1)).e (c.param p.2))

def underlyingMap (f : Bihol n Y) : C(Y,Y) := ⟨f.e,f.e.continuous⟩

/-- A closed holomorphic subgroup of Aut₀, written using its inverse
action. Regularity is expressed on the group and manifold charts,
before acting on any tensor or potential. -/
structure HolAction (P : LieChart G E) (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [BorelSpace Y]
    [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y] where
  back : G → Bihol n Y
  aut : ∀ a, AutZero (back a)
  one : ∀ y, (back 1).e y = y
  mul : ∀ a b y, (back (a*b)).e y = (back b).e ((back a).e y)
  embedding : Topology.IsEmbedding (fun a => underlyingMap (back a))
  closed : ∀ f : Bihol n Y, AutZero f →
    underlyingMap f ∈ closure (Set.range (fun a => underlyingMap (back a))) →
    ∃ a, (back a).e = f.e
  joint : Continuous (fun p : G × Y => (back p.1).e p.2)
  regular : ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (actionCoordinate P back c) (0,z) ∧
    DifferentiableAt ℂ (actionCoordinate P back c) (0,z)

namespace HolAction

variable (A : HolAction P n Y) {ω η : Forms n Y}

abbrev coord (c : Patch n Y) := actionCoordinate P A.back c

def orbit (ω : Forms n Y) (a : G) : Forms n Y := pull (A.back a) ω

lemma orbit_one (ω : Forms n Y) : A.orbit ω 1 = ω := by
  funext c
  change ω (move (A.back 1) c) = ω c
  apply congrArg ω
  refine Patch.ext rfl ?_
  funext z
  exact A.one _

lemma orbit_mul (ω : Forms n Y) (a b : G) :
    A.orbit ω (a*b) = pull (A.back a) (A.orbit ω b) := by
  funext c
  change ω (move (A.back (a*b)) c) = ω (move (A.back b) (move (A.back a) c))
  apply congrArg ω
  refine Patch.ext rfl ?_
  funext z
  exact A.mul a b _

def stabilizer (ω : Forms n Y) : Subgroup G where
  carrier := {a | A.orbit ω a = ω}
  one_mem' := A.orbit_one ω
  mul_mem' := by
    intro a b ha hb
    change A.orbit ω a = ω at ha
    change A.orbit ω b = ω at hb
    change A.orbit ω (a*b) = ω
    rw [A.orbit_mul,hb]
    exact ha
  inv_mem' := by
    intro a ha
    change A.orbit ω a = ω at ha
    change A.orbit ω a⁻¹ = ω
    calc
      _ = pull (A.back a⁻¹) (A.orbit ω a) := congrArg (pull (A.back a⁻¹)) ha.symm
      _ = ω := by rw [← A.orbit_mul,inv_mul_cancel,A.orbit_one]

lemma orbit_project {a b : G} (h : project (A.stabilizer ω) a = project (A.stabilizer ω) b) :
    A.orbit ω a = A.orbit ω b := by
  have hk : A.orbit ω (a⁻¹*b) = ω := (project_eq _ _ _).mp h
  calc
    _ = pull (A.back a) (A.orbit ω (a⁻¹*b)) := congrArg (pull (A.back a)) hk.symm
    _ = _ := by rw [← A.orbit_mul,mul_inv_cancel_left]

def j (h : H0 η ω) (q : G ⧸ A.stabilizer ω) : MabuchiSpace η :=
  mabuchiPullback η (A.back (rep q)) (A.aut _) ⟨ω,h⟩

lemma j_project (h : H0 η ω) (a : G) :
    (A.j h (project (A.stabilizer ω) a)).val = A.orbit ω a :=
  A.orbit_project (project_rep _)

lemma coord_zero (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    A.coord c (0,z) = z := by
  simp only [coord,actionCoordinate,P.symm_zero,A.one]
  exact (recover_spec c z hz).1

lemma coefficient_germ (h : Kahler ω) (c : Patch n Y) (z : Coord n)
    (hz : z ∈ c.dom) (u v : Coord n) :
    (fun p : E × Coord n => A.orbit ω (P.e.symm p.1) c p.2 u v) =ᶠ[𝓝 (0,z)]
      (fun p => ω c (A.coord c p) (fderiv ℝ (A.coord c) p (0,u))
        (fderiv ℝ (A.coord c) p (0,v))) := by
  have h1 : ContDiffAt ℝ 1 (A.coord c) (0,z) := (A.regular c z hz).1.of_le (by simp)
  have hnear : ∀ᶠ p in 𝓝 ((0 : E),z), ContDiffAt ℝ 1 (A.coord c) p := by
    apply h1.eventually <;> simp
  have hfst : Tendsto Prod.fst (𝓝 ((0 : E),z)) (𝓝 0) := continuousAt_fst
  have hsnd : Tendsto Prod.snd (𝓝 ((0 : E),z)) (𝓝 z) := continuousAt_snd
  have h₁ : ContinuousAt (fun p : E × Coord n => P.e.symm p.1) (0,z) :=
    Filter.Tendsto.comp (P.e.symm.continuousAt P.zero_mem) hfst
  have h₂ : ContinuousAt (fun p : E × Coord n => c.param p.2) (0,z) :=
    Filter.Tendsto.comp (c.hol z hz).continuousAt hsnd
  have hs : ContinuousAt (fun p : E × Coord n => (P.e.symm p.1,c.param p.2)) (0,z) :=
    h₁.prodMk h₂
  have hact : ContinuousAt (fun p : E × Coord n =>
      (A.back (P.e.symm p.1)).e (c.param p.2)) (0,z) := A.joint.continuousAt.comp hs
  have hm : (A.back (P.e.symm 0)).e (c.param z) ∈ c.param '' c.dom := by
    rw [P.symm_zero,A.one]
    exact ⟨z,hz,rfl⟩
  have hdom : ∀ᶠ p in 𝓝 ((0 : E),z), p.2 ∈ c.dom :=
    hsnd (c.openDom.mem_nhds hz)
  filter_upwards [hnear,hdom,hact (c.openImage.mem_nhds hm)] with p hp hp' him
  let d := move (A.back (P.e.symm p.1)) c
  have ht := transition d c p.2 hp' him
  have hd := hp.differentiableAt (by simp)
  have he (w : Coord n) : fderiv ℝ (recover c ∘ d.param) p.2 w =
      fderiv ℝ (A.coord c) p (0,w) := by
    have hconst : HasFDerivAt (fun _ : Coord n => p.1) (0 : Coord n →L[ℝ] E) p.2 :=
      by apply hasFDerivAt_const
    have hid : HasFDerivAt (fun x : Coord n => x) (ContinuousLinearMap.id ℝ (Coord n)) p.2 :=
      by apply hasFDerivAt_id
    exact DFunLike.congr_fun (hd.hasFDerivAt.comp p.2 (hconst.prodMk hid)).fderiv w
  have hh := h.2 d c p.2 (recover c ∘ d.param) hp' ht.1 ht.2.1 ht.2.2 u v
  rw [he,he] at hh
  exact hh

lemma coefficient_smooth (h : Kahler ω) (c : Patch n Y) (z : Coord n)
    (hz : z ∈ c.dom) (u v : Coord n) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : E × Coord n => A.orbit ω (P.e.symm p.1) c p.2 u v) (0,z) := by
  have hf := (A.regular c z hz).1
  have hd : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ (A.coord c)) (0,z) := hf.fderiv_right (by simp)
  have hw (w : Coord n) : ContDiffAt ℝ (↑(⊤ : ℕ∞))
      (fun p => fderiv ℝ (A.coord c) p (0,w)) (0,z) := hd.clm_apply contDiffAt_const
  have ha : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (ω c) (A.coord c (0,z)) := by
    rw [A.coord_zero c z hz]
    exact (h.1 c).1.contDiffAt (c.openDom.mem_nhds hz)
  exact (((ha.comp _ hf).clm_apply (hw u)).clm_apply (hw v)).congr_of_eventuallyEq
    (A.coefficient_germ h c z hz u v)

lemma coefficient_at (h : Kahler ω) (c : Patch n Y) (z u v : Coord n) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun x => A.orbit ω (P.e.symm x) c z u v) 0 := by
  by_cases hz : z ∈ c.dom
  · have hh : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun x : E => (x,z)) 0 :=
      contDiffAt_id.prodMk contDiffAt_const
    have takeSlice (i : E → E × Coord n) {g : E × Coord n → ℝ}
        (hi : ContDiffAt ℝ (↑(⊤ : ℕ∞)) i 0)
        (hg : ContDiffAt ℝ (↑(⊤ : ℕ∞)) g (i 0)) :
        ContDiffAt ℝ (↑(⊤ : ℕ∞)) (g ∘ i) 0 :=
      hg.comp (0 : E) hi
    have hslice := takeSlice (fun x => (x,z)) hh (A.coefficient_smooth h c z hz u v)
    exact hslice
  · have he : (fun x => A.orbit ω (P.e.symm x) c z u v) = (fun _ : E => (0 : ℝ)) := by
      funext x
      change ω (move (A.back (P.e.symm x)) c) z u v = 0
      rw [(h.1 (move (A.back (P.e.symm x)) c)).2.1 z hz] <;> rfl
    rw [he]
    exact contDiffAt_const

def dF (ω : Forms n Y) : E →ₗ[ℝ] Components n Y where
  toFun X c z u v := fderiv ℝ (fun x => A.orbit ω (P.e.symm x) c z u v) 0 X
  map_add' X Y := by
    funext c z u v
    exact map_add (fderiv ℝ (fun x => A.orbit ω (P.e.symm x) c z u v) 0) X Y
  map_smul' r X := by
    funext c z u v
    exact map_smul (fderiv ℝ (fun x => A.orbit ω (P.e.symm x) c z u v) 0) r X

lemma orbit_derivative (h : Kahler ω) {c : ℝ → G} {X : E} (hc : P.Curve c X)
    (d : Patch n Y) (z u v : Coord n) :
    HasDerivAt (fun t => A.orbit ω (c t) d z u v) (A.dF ω X d z u v) 0 :=
  hc.chain (fun g => A.orbit ω g d z u v)
    ((A.coefficient_at h d z u v).differentiableAt (by simp))

lemma dF_off (h : Kahler ω) (X : E) (c : Patch n Y) (z : Coord n)
    (hz : z ∉ c.dom) (u v : Coord n) : A.dF ω X c z u v = 0 := by
  apply (A.orbit_derivative h (P.line X) c z u v).unique
  refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
  apply Eventually.of_forall
  intro t
  change ω (move (A.back (P.e.symm (t • X))) c) z u v = 0
  rw [(h.1 (move (A.back (P.e.symm (t • X))) c)).2.1 z hz] <;> rfl

private lemma derivative_of_shift (w : ℝ → ℝ) (s : ℝ)
    (h : HasDerivAt (fun t => w (s+t)) 0 0) : HasDerivAt w 0 s := by
  have hs : HasDerivAt (fun t => w (s+t)) 0 (s-s) := by rw [sub_self]; exact h
  have hsub : HasDerivAt (fun u => u-s) 1 s := (hasDerivAt_id' s).sub_const s
  have he : (fun u => w (s+u)) ∘ (fun u => u-s) = w := by
    funext u
    change w (s + (u-s)) = w u
    rw [add_comm,sub_add_cancel]
  have reparam (g : ℝ → ℝ) (hg : HasDerivAt g 1 s)
      (hw : HasDerivAt (fun t => w (s+t)) 0 (g s)) :
      HasDerivAt ((fun t => w (s+t)) ∘ g) 0 s := by
    simpa using hw.comp s hg
  have hx := reparam (fun u => u-s) hsub hs
  rw [he] at hx
  exact hx

/-- The path s ↦ t sin s stays in the given ball and joins 0 to t.
This reduces local constancy to the scalar zero-derivative theorem. -/
private lemma constant_in_ball (w : ℝ → ℝ) {r : ℝ}
    (h : ∀ s ∈ Metric.ball (0 : ℝ) r, HasDerivAt (fun u => w (s+u)) 0 0)
    {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) r) : w t = w 0 := by
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
  have hd (s : ℝ) : HasDerivAt (fun u => w (t * Real.sin u)) 0 s := by
    have hm : t * Real.sin s ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg t)
        (Real.abs_sin_le_one s)) ht
    have aux (p : ℝ → ℝ) (hp : DifferentiableAt ℝ p s)
        (hmem : p s ∈ Metric.ball (0 : ℝ) r) : HasDerivAt (w ∘ p) 0 s := by
      simpa using (derivative_of_shift w (p s) (h _ hmem)).comp s hp.hasDerivAt
    exact aux (fun u => t * Real.sin u)
      ((Real.hasDerivAt_sin s).const_mul t).differentiableAt hm
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) (Real.pi / 2) 0
  simpa only [Real.sin_pi_div_two,Real.sin_zero,mul_one,mul_zero] using he

/-- The action law transports the zero orbit derivative along a curve
whose left velocity is X throughout the time interval. -/
private lemma fixed_in_ball (h : Kahler ω) {X : E} (hx : A.dF ω X = 0)
    {c : ℝ → G} (hc : P.Curve c X) {r t : ℝ}
    (hb : Metric.ball (0 : ℝ) r ⊆
      {s | P.Curve (fun l => (c s)⁻¹ * c (s+l)) X})
    (ht : t ∈ Metric.ball (0 : ℝ) r) : c t ∈ A.stabilizer ω := by
  change A.orbit ω (c t) = ω
  funext d z
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  let w := fun s : ℝ => A.orbit ω (c s) d z u v
  have hd (s : ℝ) (hs : s ∈ Metric.ball (0 : ℝ) r) :
      HasDerivAt (fun l => w (s+l)) 0 0 := by
    have hcs : P.Curve (fun l => (c s)⁻¹ * c (s+l)) X := hb hs
    have hv := A.orbit_derivative h hcs (move (A.back (c s)) d) z u v
    rw [hx] at hv
    refine hv.congr_of_eventuallyEq ?_
    apply Eventually.of_forall
    intro l
    change A.orbit ω (c (s+l)) d z u v =
      pull (A.back (c s)) (A.orbit ω ((c s)⁻¹ * c (s+l))) d z u v
    rw [← A.orbit_mul,mul_inv_cancel_left]
  simpa only [w,hc.start,A.orbit_one] using constant_in_ball w hd ht

lemma exp_fixed (h : Kahler ω) (L : P.Exponential) {X : E} (hx : A.dF ω X = 0) :
    ∀ t : ℝ, L.exp (t • X) ∈ A.stabilizer ω := by
  intro t
  have ht : t ∈ Metric.ball (0 : ℝ) (dist t 0 + 1) :=
    Metric.mem_ball.mpr (lt_add_one _)
  refine A.fixed_in_ball h hx (L.tangent X) ?_ ht
  intro s _
  change P.Curve (fun u : ℝ => (L.exp (s • X))⁻¹ * L.exp ((s+u) • X)) X
  simpa only [L.add_time,inv_mul_cancel_left] using L.tangent X

lemma dF_lie (h : Kahler ω) {X : E} (hx : X ∈ P.lie (A.stabilizer ω)) :
    A.dF ω X = 0 := by
  obtain ⟨c,hc,hk⟩ := hx
  funext d z u v
  apply (A.orbit_derivative h hc d z u v).unique
  refine (hasDerivAt_const (0 : ℝ) (ω d z u v)).congr_of_eventuallyEq ?_
  filter_upwards [hk] with t ht
  have he : A.orbit ω (c t) = ω := ht
  rw [he]

/-- The infinitesimal stabilizer is the kernel of the orbit differential.
The local group integral curve is constructed from the chart. Its orbit
has zero derivative throughout a common neighborhood of time zero. -/
theorem kernel [FiniteDimensional ℝ E] (h : Kahler ω) :
    LinearMap.ker (A.dF ω) = P.lie (A.stabilizer ω) := by
  ext X
  change A.dF ω X = 0 ↔ X ∈ P.lie (A.stabilizer ω)
  refine ⟨?_,A.dF_lie h⟩
  intro hx
  obtain ⟨c,hc,hshift⟩ := P.exists_local_generator X
  have hn : {s : ℝ | P.Curve (fun t => (c s)⁻¹ * c (s+t)) X} ∈ 𝓝 0 := hshift
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨c,hc,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  exact A.fixed_in_ball h hx hc hb ht

lemma exp_iff (h : Kahler ω) (L : P.Exponential) (X : E) :
    A.dF ω X = 0 ↔ ∀ t : ℝ, L.exp (t • X) ∈ A.stabilizer ω := by
  refine ⟨A.exp_fixed h L,?_⟩
  intro hx
  exact A.dF_lie h ⟨_,L.tangent X,Eventually.of_forall hx⟩

def field (c : Patch n Y) (X : E) (z : Coord n) := fderiv ℝ (A.coord c) (0,z) (X,0)

lemma field_I (c : Patch n Y) (X : E) (z : Coord n) (hz : z ∈ c.dom) :
    A.field c (Complex.I • X) z = Complex.I • A.field c X z := by
  have hd := (A.regular c z hz).2.hasFDerivAt.restrictScalars ℝ
  unfold field
  rw [hd.fderiv]
  change fderiv ℂ (A.coord c) (0,z) (Complex.I • X,0) =
    Complex.I • fderiv ℂ (A.coord c) (0,z) (X,0)
  rw [show (Complex.I • X,(0 : Coord n)) = Complex.I • (X,(0 : Coord n)) by simp,
    map_smul]

lemma dF_contraction (h : Kahler ω) (X : E) (p : Y → ℝ)
    (hp : SmoothPotential (n := n) p)
    (hi : ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom → ∀ v,
      ω c z (A.field c X z) v = -fderiv ℝ (p ∘ c.param) z (Complex.I • v) / 2)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    A.dF ω X c z a b = ddc p c z a b := by
  have hn := c.openDom.mem_nhds hz
  have ha := ((h.1 c).1.contDiffAt hn).differentiableAt (by simp)
  have hpd : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ (p ∘ c.param)) z :=
    ((hp.2 c).contDiffAt hn).fderiv_right (by simp)
  have h0 : ∀ᶠ y in 𝓝 z, A.coord c (0,y) = y := by
    filter_upwards [hn] with y hy
    exact A.coord_zero c y hy
  have halt : ∀ᶠ y in 𝓝 z, ∀ v, ω c y v v = 0 := by
    filter_upwards [hn] with y hy
    exact (local_facts h c y hy).1
  have hcon : ∀ᶠ y in 𝓝 z, ∀ v, ω c y (A.field c X y) v =
      -fderiv ℝ (p ∘ c.param) y (Complex.I • v) / 2 := by
    filter_upwards [hn] with y hy
    exact hi c y hy
  have hv := cartan X ha (A.regular c z hz).1 (hpd.differentiableAt (by simp)) h0 halt
    (local_facts h c z hz).2.2.2 hcon a b
  apply (A.orbit_derivative h (P.line X) c z a b).unique
  refine hv.congr_of_eventuallyEq ?_
  have ht : Tendsto (fun t : ℝ => (t • X,z)) (𝓝 0) (𝓝 (0,z)) := by
    simpa only [ContinuousAt,zero_smul] using
      (show ContinuousAt (fun t : ℝ => (t • X,z)) 0 from
        (continuousAt_id.smul continuousAt_const).prodMk continuousAt_const)
  exact ht.eventually (A.coefficient_germ h c z hz a b)

end HolAction
end ComplexFiberBundle.Geometry.Mabuchi.Orbit
end
