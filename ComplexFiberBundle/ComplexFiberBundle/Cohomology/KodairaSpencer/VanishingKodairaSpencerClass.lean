import ComplexFiberBundle.Cohomology.KodairaSpencer.FiberKodairaSpencer
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

noncomputable section

open Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry.AdaptedFrames

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry.FiberKS223

/-
arXiv:2602.13838v3, §2, Corollary 2.23 (cor:rel_hol_ks_vanish).
We use the Čech representative from the proof of Proposition 2.22.
The total coordinate changes are real smooth and holomorphic along the
fibers. The two horizontal lifts give holomorphic zero-cochains whose
differences are the two components of the Kodaira–Spencer cocycle.
The equivalence fiberPoints below verifies that the imported fiber
contains exactly all points over s, preserving their values in X.
Vanishing holds already on the adapted cover. Comparison with the
separate intrinsic sheaf implementation for holomorphic submersions
remains outside this argument.
-/

universe u

variable {X S B V ι : Type u}
  [TopologicalSpace X] [TopologicalSpace S]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

/-- The imported geometric fiber is equivalent to the full set-theoretic
fiber, with no choice of a component, chart or distinguished point. -/
def fiberPoints (f : X → S) (s : S) :
    Atlas.Fiber f s ≃ {x : X // f x = s} where
  toFun p := ⟨p.val, by first | exact p.2 | exact Eq.symm p.2⟩
  invFun p := ⟨p.val, by first | exact p.2 | exact Eq.symm p.2⟩
  left_inv p := by
    cases p
    rfl
  right_inv p := by
    cases p
    rfl

theorem fiberPoints_val (f : X → S) (s : S) (p : Atlas.Fiber f s) :
    (fiberPoints f s p).val = p.val := rfl

theorem fiberPoints_symm_val (f : X → S) (s : S) (p : {x : X // f x = s}) :
    ((fiberPoints f s).symm p).val = p.val := rfl

/-- Every point of X over s occurs in the imported fiber, and conversely. -/
theorem fiber_val_iff (f : X → S) (s : S) (x : X) :
    (∃ p : Atlas.Fiber f s, p.val = x) ↔ f x = s := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := h
    rw [← hp, ← fiberPoints_val f s p]
    exact (fiberPoints f s p).property
  · intro hx
    exact ⟨(fiberPoints f s).symm ⟨x,hx⟩,fiberPoints_symm_val f s ⟨x,hx⟩⟩

def transition (c : ι → OpenPartialHomeomorph X (B × V))
    (i j : ι) (p : B × V) : B × V :=
  c i ((c j).symm p)

def changeD (c : ι → OpenPartialHomeomorph X (B × V))
    (i j : ι) (x : X) : (B × V) →L[ℝ] (B × V) :=
  fderiv ℝ (transition c i j) (c j x)

/-- Adapted coordinates for a complex fiber bundle. The vertical differential
is complex linear, whereas the total differential is taken over ℝ. -/
structure Charts (f : X → S) (ι : Type u) where
  base : ι → OpenPartialHomeomorph S B
  chart : ι → OpenPartialHomeomorph X (B × V)
  covers : ∀ x : X, ∃ i, x ∈ (chart i).source
  baseHol : ∀ i, MDifferentiableOn 𝓘(ℂ,B) 𝓘(ℂ,B) (base i) (base i).source ∧
    MDifferentiableOn 𝓘(ℂ,B) 𝓘(ℂ,B) (base i).symm (base i).target
  over : ∀ i x, x ∈ (chart i).source →
    f x ∈ (base i).source ∧ (chart i x).1 = base i (f x)
  smooth : ∀ i j x, x ∈ (chart i).source → x ∈ (chart j).source →
    ContDiffAt ℝ ∞ (transition chart i j) (chart j x)
  vertical : ∀ i j x, x ∈ (chart i).source → x ∈ (chart j).source →
    ∃ L : V →L[ℂ] V, ∀ z : V, changeD chart i j x (0,z) = (0,L z)

inductive LiftKind where
  | oneZero
  | zeroOne

def LiftKind.phase : LiftKind → ℂ
  | .oneZero => Complex.I
  | .zeroOne => -Complex.I

def LiftKind.other : LiftKind → LiftKind
  | .oneZero => .zeroOne
  | .zeroOne => .oneZero

namespace Charts

variable {f : X → S} (A : Charts (B := B) (V := V) f ι)

/-- Chain rule on a triple overlap. -/
theorem changeD_chain (i j k : ι) (x : X)
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source)
    (hk : x ∈ (A.chart k).source) :
    changeD A.chart i k x = (changeD A.chart i j x).comp (changeD A.chart j k x) := by
  have he : transition A.chart j k (A.chart k x) = A.chart j x := by
    unfold transition
    rw [(A.chart k).left_inv hk]
  have hy : (A.chart k).symm (A.chart k x) ∈ (A.chart j).source := by
    rw [(A.chart k).left_inv hk]
    exact hj
  have hn : ∀ᶠ y in 𝓝 (A.chart k x), (A.chart k).symm y ∈ (A.chart j).source :=
    ((A.chart k).symm.continuousAt ((A.chart k).map_source hk)).eventually
      ((A.chart j).open_source.mem_nhds hy)
  have hcomp : transition A.chart i k =ᶠ[𝓝 (A.chart k x)]
      (transition A.chart i j) ∘ (transition A.chart j k) := by
    filter_upwards [hn] with p hp
    change A.chart i ((A.chart k).symm p) =
      A.chart i ((A.chart j).symm (A.chart j ((A.chart k).symm p)))
    rw [(A.chart j).left_inv hp]
  have h₁ : DifferentiableAt ℝ (transition A.chart i j)
      (transition A.chart j k (A.chart k x)) := by
    rw [he]
    exact (A.smooth i j x hi hj).differentiableAt (by simp)
  have h₂ := (A.smooth j k x hj hk).differentiableAt (by simp)
  have hd := ((h₁.hasFDerivAt.comp (A.chart k x) h₂.hasFDerivAt).congr_of_eventuallyEq
    hcomp).fderiv
  rw [he] at hd
  exact hd

def fiberD (i j : ι) (x : X) : V →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ B V).comp ((changeD A.chart i j x).comp
    ((0 : V →L[ℝ] B).prod (ContinuousLinearMap.id ℝ V)))

def horizontalD (i j : ι) (x : X) : B →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ B V).comp ((changeD A.chart i j x).comp
    ((ContinuousLinearMap.id ℝ B).prod (0 : B →L[ℝ] V)))

theorem fiberD_chain (i j k : ι) (x : X)
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source)
    (hk : x ∈ (A.chart k).source) (z : V) :
    A.fiberD i j x (A.fiberD j k x z) = A.fiberD i k x z := by
  obtain ⟨L,hL⟩ := A.vertical j k x hj hk
  have hv : changeD A.chart j k x (0,z) = (0,A.fiberD j k x z) := by
    change changeD A.chart j k x (0,z) = (0,(changeD A.chart j k x (0,z)).2)
    rw [hL z]
  have h := congrArg (fun T : (B × V) →L[ℝ] (B × V) => T (0,z))
    (A.changeD_chain i j k x hi hj hk)
  change changeD A.chart i k x (0,z) =
    changeD A.chart i j x (changeD A.chart j k x (0,z)) at h
  rw [hv] at h
  exact congrArg Prod.snd h.symm

/-- Store vertical tangent vectors in one common frame at each point.
The frame can vary arbitrarily because holomorphy is tested in charts. -/
def put (i : ι) (x : X) : V →L[ℝ] V :=
  A.fiberD (Classical.choose (A.covers x)) i x

theorem put_fiberD (i j : ι) (x : X)
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) (z : V) :
    A.put i x (A.fiberD i j x z) = A.put j x z :=
  A.fiberD_chain (Classical.choose (A.covers x)) i j x
    (Classical.choose_spec (A.covers x)) hi hj z

def baseVector (i : ι) (s : S) : TangentSpace 𝓘(ℂ,B) s →L[ℂ] B :=
  mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) (A.base i) s

def entry (G : ι → B × V → (B →L[ℝ] V)) (s : S) (i : ι)
    (x : Atlas.Fiber f s) (v : TangentSpace 𝓘(ℂ,B) s) : V :=
  G i (A.base i s,(A.chart i x.val).2) (A.baseVector i s v)

/-- For a complexified vector with components P and conjugate Q, the
real differential acts on P + Q and i(P - Q) separately. The bidegree
specifies the projection of the lift onto the base. -/
def liftPair (q : LiftKind) (G H : ι → B × V → (B →L[ℝ] V))
    (s : S) (i : ι) (x : Atlas.Fiber f s) (v : TangentSpace 𝓘(ℂ,B) s) :
    (B × V) × (B × V) :=
  let u := A.baseVector i s v
  let a := A.entry G s i x v
  let b := A.entry H s i x v
  ((u,a+b),(q.phase • u,Complex.I • (a-b)))

/-- A smooth horizontal lift in adapted coordinates. Both vertical
components are retained. Agreement uses the full real chart differential. -/
structure Connection (q : LiftKind) where
  gamma : ι → B × V → (B →L[ℝ] V)
  barGamma : ι → B × V → (B →L[ℝ] V)
  smooth : ∀ i, ContDiffOn ℝ ∞ (gamma i) (A.chart i).target ∧
    ContDiffOn ℝ ∞ (barGamma i) (A.chart i).target
  linearity : ∀ i p, p ∈ (A.chart i).target → ∀ u : B,
    gamma i p (Complex.I • u) = q.phase • gamma i p u ∧
    barGamma i p (Complex.I • u) = q.other.phase • barGamma i p u
  agree : ∀ (s : S) (i j : ι) (x : Atlas.Fiber f s),
    x.val ∈ (A.chart i).source → x.val ∈ (A.chart j).source →
    ∀ v : TangentSpace 𝓘(ℂ,B) s,
      let D := changeD A.chart i j x.val
      let p := A.liftPair q gamma barGamma s j x v
      (D p.1,D p.2) = A.liftPair q gamma barGamma s i x v

/-- Fiberwise holomorphy of the coefficient of the vertical (1,0)
field, precisely the coefficient differentiated in Proposition 2.22. -/
def FiberHolomorphic (G : ι → B × V → (B →L[ℝ] V)) : Prop :=
  ∀ (s : S) (i : ι) (x : Atlas.Fiber f s), x.val ∈ (A.chart i).source →
    ∀ u : B, DifferentiableAt ℂ (fun z => G i (A.base i s,z) u) (A.chart i x.val).2

def RelativelyHolomorphic (n : A.Connection .oneZero) : Prop :=
  A.FiberHolomorphic n.gamma

def MixedRelativelyHolomorphic (n : A.Connection .zeroOne) : Prop :=
  A.FiberHolomorphic n.gamma

/-- The two Wirtinger derivatives of the vertical coordinate change in
the base direction. The conjugate tangent is stored in its underlying
additive group. -/
def shift (s : S) (q : LiftKind) (i j : ι) (x : Atlas.Fiber f s)
    (v : TangentSpace 𝓘(ℂ,B) s) : V :=
  (2 : ℂ)⁻¹ • (A.horizontalD i j x.val (A.baseVector j s v) -
    Complex.I • A.horizontalD i j x.val (q.phase • A.baseVector j s v))

theorem shift_add (s : S) (q : LiftKind) (i j : ι) (x : Atlas.Fiber f s)
    (v w : TangentSpace 𝓘(ℂ,B) s) :
    A.shift s q i j x (v+w) = A.shift s q i j x v + A.shift s q i j x w := by
  simp only [shift, map_add, smul_add, smul_sub]
  abel

private theorem recover (d e a b r t : V) (hd : d + (r+t) = a+b)
    (he : e + Complex.I • (r-t) = Complex.I • (a-b)) :
    a = (2 : ℂ)⁻¹ • (d - Complex.I • e) + r := by
  have hi (w : V) : Complex.I • (Complex.I • w) = -w := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hh : Complex.I • (e + Complex.I • (r-t)) =
      Complex.I • (Complex.I • (a-b)) := congrArg (fun w : V => Complex.I • w) he
  rw [smul_add, hi, hi] at hh
  have h : d - Complex.I • e = (2 : ℂ) • (a-r) := by
    rw [eq_sub_of_add_eq hd, eq_sub_of_add_eq hh, two_smul ℂ]
    abel
  rw [h, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul,
    sub_add_cancel]

/-- Derive the transformation law for Γ from agreement of the lifts. -/
theorem gamma_change {q : LiftKind} (n : A.Connection q) (s : S)
    (i j : ι) (x : Atlas.Fiber f s) (hi : x.val ∈ (A.chart i).source)
    (hj : x.val ∈ (A.chart j).source) (v : TangentSpace 𝓘(ℂ,B) s) :
    A.entry n.gamma s i x v = A.shift s q i j x v +
      A.fiberD i j x.val (A.entry n.gamma s j x v) := by
  let a := A.entry n.gamma s i x v
  let b := A.entry n.barGamma s i x v
  let c := A.entry n.gamma s j x v
  let d := A.entry n.barGamma s j x v
  let u := A.baseVector j s v
  have h := n.agree s i j x hi hj v
  have hp := congrArg (fun p : (B × V) × (B × V) => p.1.2) h
  have hm := congrArg (fun p : (B × V) × (B × V) => p.2.2) h
  change (changeD A.chart i j x.val (u,c+d)).2 = a+b at hp
  change (changeD A.chart i j x.val (q.phase • u,Complex.I • (c-d))).2 =
    Complex.I • (a-b) at hm
  obtain ⟨L,hL⟩ := A.vertical i j x.val hi hj
  have hsplit (w : B) (z : V) :
      (changeD A.chart i j x.val (w,z)).2 = A.horizontalD i j x.val w + L z := by
    have hwz : (w,z) = ((w,0) + (0,z) : B × V) := by
      apply Prod.ext
      · exact (add_zero w).symm
      · exact (zero_add z).symm
    have hpair : changeD A.chart i j x.val (w,z) =
        changeD A.chart i j x.val (w,0) + (0,L z) := by
      rw [hwz, map_add, hL z]
    exact congrArg Prod.snd hpair
  rw [hsplit, map_add L] at hp
  rw [hsplit, map_smul L Complex.I (c-d), map_sub L] at hm
  have hc : A.fiberD i j x.val c = L c := congrArg Prod.snd (hL c)
  change a = (2 : ℂ)⁻¹ • (A.horizontalD i j x.val u -
    Complex.I • A.horizontalD i j x.val (q.phase • u)) + A.fiberD i j x.val c
  rw [hc]
  exact recover _ _ _ _ _ _ hp hm

/- The Čech complex on the fiber. Sections are represented by functions
on the fiber, with their values outside the indicated open set ignored.
Holomorphic tangent sections are generated additively by coordinate
vector fields with holomorphic coefficients. Every open set used here
is contained in a coordinate chart. -/

def patch (s : S) (i : ι) : Set (Atlas.Fiber f s) :=
  {x | x.val ∈ (A.chart i).source}

/-- The restricted coordinate patches cover exactly the full fiber in X.
Consequently the cochains below test every point lying over s. -/
theorem covered_iff (s : S) (x : X) :
    (∃ (i : ι) (p : Atlas.Fiber f s), p.val = x ∧ p ∈ A.patch s i) ↔ f x = s := by
  constructor
  · intro h
    obtain ⟨i,p,hp,_⟩ := h
    exact (fiber_val_iff f s x).mp ⟨p,hp⟩
  · intro hx
    obtain ⟨p,hp⟩ := (fiber_val_iff f s x).mpr hx
    obtain ⟨i,hi⟩ := A.covers x
    refine ⟨i,p,hp,?_⟩
    change p.val ∈ (A.chart i).source
    rw [hp]
    exact hi

def holFields (s : S) (U : Set (Atlas.Fiber f s)) :
    AddSubgroup (Atlas.Fiber f s → V) :=
  AddSubgroup.closure {t | ∃ (i : ι) (g : V → V), ∀ x ∈ U,
    x ∈ A.patch s i ∧ DifferentiableAt ℂ g (A.chart i x.val).2 ∧
    t x = A.put i x.val (g (A.chart i x.val).2)}

theorem restrict_fields (s : S) {U W : Set (Atlas.Fiber f s)} (h : U ⊆ W) :
    A.holFields s W ≤ A.holFields s U := by
  unfold holFields
  apply AddSubgroup.closure_mono
  intro t ht
  obtain ⟨i,g,hg⟩ := ht
  exact ⟨i,g,fun x hx => hg x (h hx)⟩

def cocycles (s : S) : AddSubgroup (ι → ι → Atlas.Fiber f s → V) where
  carrier := {c | (∀ i j, c i j ∈ A.holFields s (A.patch s i ∩ A.patch s j)) ∧
    ∀ i j k (x : Atlas.Fiber f s), x ∈ A.patch s i → x ∈ A.patch s j →
      x ∈ A.patch s k → c i j x + c j k x = c i k x}
  zero_mem' := by
    refine ⟨fun i j => (A.holFields s (A.patch s i ∩ A.patch s j)).zero_mem, ?_⟩
    intro i j k x hi hj hk
    change (0 : V) + 0 = 0
    exact zero_add _
  add_mem' := by
    intro c d hc hd
    refine ⟨fun i j => (A.holFields s (A.patch s i ∩ A.patch s j)).add_mem
      (hc.1 i j) (hd.1 i j), ?_⟩
    intro i j k x hi hj hk
    change c i j x + d i j x + (c j k x + d j k x) = c i k x + d i k x
    rw [add_add_add_comm, hc.2 i j k x hi hj hk, hd.2 i j k x hi hj hk]
  neg_mem' := by
    intro c hc
    refine ⟨fun i j => (A.holFields s (A.patch s i ∩ A.patch s j)).neg_mem
      (hc.1 i j), ?_⟩
    intro i j k x hi hj hk
    change -(c i j x) + -(c j k x) = -(c i k x)
    rw [← hc.2 i j k x hi hj hk]
    abel

/-- The paper uses δσ = -θ, so the primitive is written σᵢ - σⱼ. -/
def IsBoundary (s : S) (c : ι → ι → Atlas.Fiber f s → V) : Prop :=
  ∃ σ : ι → Atlas.Fiber f s → V, (∀ i, σ i ∈ A.holFields s (A.patch s i)) ∧
    ∀ i j (x : Atlas.Fiber f s), x ∈ A.patch s i → x ∈ A.patch s j →
      c i j x = σ i x - σ j x

theorem cocycle_of_boundary (s : S) {c : ι → ι → Atlas.Fiber f s → V}
    (h : A.IsBoundary s c) : c ∈ A.cocycles s := by
  obtain ⟨σ,hσ,e⟩ := h
  refine ⟨?_,?_⟩
  · intro i j
    let U := A.patch s i ∩ A.patch s j
    have hi : σ i ∈ A.holFields s U :=
      A.restrict_fields s (show U ⊆ A.patch s i from fun _ hx => hx.1) (hσ i)
    have hj : σ j ∈ A.holFields s U :=
      A.restrict_fields s (show U ⊆ A.patch s j from fun _ hx => hx.2) (hσ j)
    have hzero : c i j - (σ i - σ j) ∈ A.holFields s U := by
      unfold holFields
      refine AddSubgroup.subset_closure ?_
      refine ⟨i,fun _ => 0,?_⟩
      intro x hx
      refine ⟨hx.1,(hasFDerivAt_const (𝕜 := ℂ) (0 : V)
        (A.chart i x.val).2).differentiableAt,?_⟩
      change c i j x - (σ i x - σ j x) = A.put i x.val 0
      rw [e i j x hx.1 hx.2, sub_self, map_zero]
    have hm := (A.holFields s U).add_mem hzero ((A.holFields s U).sub_mem hi hj)
    rw [sub_add_cancel] at hm
    exact hm
  · intro i j k x hi hj hk
    rw [e i j x hi hj, e j k x hj hk, e i k x hi hk]
    abel

def coboundaries (s : S) : AddSubgroup ↥(A.cocycles s) where
  carrier := {c | A.IsBoundary s c.val}
  zero_mem' := by
    refine ⟨fun _ _ => 0,fun i => (A.holFields s (A.patch s i)).zero_mem,?_⟩
    intro i j x hi hj
    change (0 : V) = 0 - 0
    rw [sub_zero]
  add_mem' := by
    intro c d hc hd
    obtain ⟨σ,hσ,eσ⟩ := hc
    obtain ⟨τ,hτ,eτ⟩ := hd
    refine ⟨fun i => σ i + τ i,
      fun i => (A.holFields s (A.patch s i)).add_mem (hσ i) (hτ i),?_⟩
    intro i j x hi hj
    change c.val i j x + d.val i j x =
      (σ i x + τ i x) - (σ j x + τ j x)
    rw [eσ i j x hi hj, eτ i j x hi hj]
    abel
  neg_mem' := by
    intro c hc
    obtain ⟨σ,hσ,eσ⟩ := hc
    refine ⟨fun i => -σ i,fun i => (A.holFields s (A.patch s i)).neg_mem (hσ i),?_⟩
    intro i j x hi hj
    change -(c.val i j x) = -(σ i x) - -(σ j x)
    rw [eσ i j x hi hj]
    abel

abbrev CechH1 (s : S) := ↥(A.cocycles s) ⧸ A.coboundaries s

/-- The Kodaira–Spencer cochain is defined solely from the coordinate
changes. Its arguments are the holomorphic and conjugate base directions. -/
def theta (s : S) (v : TangentSpace 𝓘(ℂ,B) s × TangentSpace 𝓘(ℂ,B) s)
    (i j : ι) (x : Atlas.Fiber f s) : V :=
  A.put i x.val (A.shift s .oneZero i j x v.1) +
    A.put i x.val (A.shift s .zeroOne i j x v.2)

def cocycleMap (s : S) (hz : ∀ v, A.theta s v ∈ A.cocycles s) :
    (TangentSpace 𝓘(ℂ,B) s × TangentSpace 𝓘(ℂ,B) s) →+ ↥(A.cocycles s) where
  toFun v := ⟨A.theta s v,hz v⟩
  map_zero' := by
    apply Subtype.ext
    change A.theta s (0,0) = 0
    funext i j x
    simp [theta, shift]
  map_add' v w := by
    apply Subtype.ext
    change A.theta s (v+w) = A.theta s v + A.theta s w
    funext i j x
    have h₁ : (v+w).1 = v.1 + w.1 := rfl
    have h₂ : (v+w).2 = v.2 + w.2 := rfl
    simp only [theta, Pi.add_apply, h₁, h₂, A.shift_add, map_add]
    exact add_add_add_comm _ _ _ _

/-- The proof argument certifies that the coordinate cocycles define
classes. It contributes no data to the resulting homomorphism. -/
def kodairaSpencer (s : S) (hz : ∀ v, A.theta s v ∈ A.cocycles s) :
    (TangentSpace 𝓘(ℂ,B) s × TangentSpace 𝓘(ℂ,B) s) →+ A.CechH1 s :=
  (QuotientAddGroup.mk' (A.coboundaries s)).comp (A.cocycleMap s hz)

/-- The local vertical vector field Γᵅ∂ᵅ used as a Čech primitive. -/
def sigma {q : LiftKind} (n : A.Connection q) (s : S)
    (v : TangentSpace 𝓘(ℂ,B) s) (i : ι) (x : Atlas.Fiber f s) : V :=
  A.put i x.val (A.entry n.gamma s i x v)

theorem sigma_hol {q : LiftKind} (n : A.Connection q)
    (h : A.FiberHolomorphic n.gamma) (s : S) (v : TangentSpace 𝓘(ℂ,B) s) (i : ι) :
    A.sigma n s v i ∈ A.holFields s (A.patch s i) := by
  unfold holFields
  refine AddSubgroup.subset_closure ?_
  refine ⟨i,fun z => n.gamma i (A.base i s,z) (A.baseVector i s v),?_⟩
  intro x hx
  exact ⟨hx,h s i x hx (A.baseVector i s v),rfl⟩

theorem shift_coboundary {q : LiftKind} (n : A.Connection q) (s : S)
    (v : TangentSpace 𝓘(ℂ,B) s) (i j : ι) (x : Atlas.Fiber f s)
    (hi : x ∈ A.patch s i) (hj : x ∈ A.patch s j) :
    A.put i x.val (A.shift s q i j x v) = A.sigma n s v i x - A.sigma n s v j x := by
  unfold sigma
  rw [A.gamma_change n s i j x hi hj v, map_add, A.put_fiberD i j x.val hi hj]
  abel

/-- The sum of the two holomorphic zero-cochains trivializes the entire
Kodaira–Spencer cocycle, including both types of base directions. -/
theorem theta_boundary
    (h10 : ∃ n : A.Connection .oneZero, A.RelativelyHolomorphic n)
    (h01 : ∃ n : A.Connection .zeroOne, A.MixedRelativelyHolomorphic n)
    (s : S) (v : TangentSpace 𝓘(ℂ,B) s × TangentSpace 𝓘(ℂ,B) s) :
    A.IsBoundary s (A.theta s v) := by
  obtain ⟨m,hm⟩ := h10
  obtain ⟨n,hn⟩ := h01
  refine ⟨fun i => A.sigma m s v.1 i + A.sigma n s v.2 i,?_,?_⟩
  · intro i
    exact (A.holFields s (A.patch s i)).add_mem
      (A.sigma_hol m hm s v.1 i) (A.sigma_hol n hn s v.2 i)
  · intro i j x hi hj
    change A.put i x.val (A.shift s .oneZero i j x v.1) +
      A.put i x.val (A.shift s .zeroOne i j x v.2) =
      (A.sigma m s v.1 i x + A.sigma n s v.2 i x) -
      (A.sigma m s v.1 j x + A.sigma n s v.2 j x)
    rw [A.shift_coboundary m s v.1 i j x hi hj,
      A.shift_coboundary n s v.2 i j x hi hj]
    abel

/-- The primitive identity also holds with explicit quantification over
all x in X satisfying f x = s, on every relevant chart overlap. -/
theorem theta_boundary_full_fiber
    (h10 : ∃ n : A.Connection .oneZero, A.RelativelyHolomorphic n)
    (h01 : ∃ n : A.Connection .zeroOne, A.MixedRelativelyHolomorphic n)
    (s : S) (v : TangentSpace 𝓘(ℂ,B) s × TangentSpace 𝓘(ℂ,B) s) :
    ∃ σ : ι → Atlas.Fiber f s → V,
      (∀ i, σ i ∈ A.holFields s (A.patch s i)) ∧
      ∀ i j (x : X) (hx : f x = s),
        x ∈ (A.chart i).source → x ∈ (A.chart j).source →
        let p := (fiberPoints f s).symm ⟨x,hx⟩
        A.theta s v i j p = σ i p - σ j p := by
  obtain ⟨σ,hσ,e⟩ := A.theta_boundary h10 h01 s v
  refine ⟨σ,hσ,?_⟩
  intro i j x hx hi hj
  let p := (fiberPoints f s).symm ⟨x,hx⟩
  have hp : p.val = x := fiberPoints_symm_val f s ⟨x,hx⟩
  have hpi : p ∈ A.patch s i := by
    change p.val ∈ (A.chart i).source
    rw [hp]
    exact hi
  have hpj : p ∈ A.patch s j := by
    change p.val ∈ (A.chart j).source
    rw [hp]
    exact hj
  exact e i j p hpi hpj

theorem theta_cocycle
    (h10 : ∃ n : A.Connection .oneZero, A.RelativelyHolomorphic n)
    (h01 : ∃ n : A.Connection .zeroOne, A.MixedRelativelyHolomorphic n)
    (s : S) : ∀ v, A.theta s v ∈ A.cocycles s :=
  fun v => A.cocycle_of_boundary s (A.theta_boundary h10 h01 s v)

/-- Corollary 2.23. The Kodaira–Spencer homomorphism vanishes at every
base point. No compactness, connectedness or purity assumption is used. -/
theorem corollary223
    (h10 : ∃ n : A.Connection .oneZero, A.RelativelyHolomorphic n)
    (h01 : ∃ n : A.Connection .zeroOne, A.MixedRelativelyHolomorphic n) :
    ∀ s : S, A.kodairaSpencer s (A.theta_cocycle h10 h01 s) = 0 := by
  intro s
  apply AddMonoidHom.ext
  intro v
  let z : ↥(A.cocycles s) := ⟨A.theta s v,A.theta_cocycle h10 h01 s v⟩
  change (QuotientAddGroup.mk z : ↥(A.cocycles s) ⧸ A.coboundaries s) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact A.theta_boundary h10 h01 s v

end Charts
end NzLean.ComplexGeometry.FiberKS223
end
