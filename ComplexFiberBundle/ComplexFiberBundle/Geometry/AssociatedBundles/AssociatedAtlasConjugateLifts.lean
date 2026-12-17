import ComplexFiberBundle.Geometry.HolomorphicConnections.RelativeLiftingTorsors
import ComplexFiberBundle.Geometry.DolbeaultOperators.SmoothGluingOfInducingLifts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

noncomputable section

open Set Filter
open scoped ContDiff Topology
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.ComplexGeometry
open NzLean.ComplexGeometry.C219
open NzLean.ComplexGeometry.AdaptedLifts (holReal)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.DifferentialGeometry.AssociatedAtlasConjugateLifts

/- Li–Sheng, arXiv 2602.13838v3, §2, Associated bundles, Lemma 2.30
   and the image-inclusion step of Lemma 2.31 near line 1009.
   We use the section presentation of a smooth principal bundle and
   the gauge transformation law for its Lie-algebra-valued forms.
   The associated space is the balanced quotient with quotient topology.
   The splitting types and Dolbeault projections are those of Corollary 2.19. -/

universe u v w

private lemma contChain {X Z T : Type u} [TopologicalSpace X]
    [TopologicalSpace Z] [TopologicalSpace T]
    (x : X) (f : X → Z) (g : Z → T)
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (fun t => g (f t)) x :=
  hg.comp hf

private lemma smoothChain (𝕜 : Type) [NontriviallyNormedField 𝕜]
    {X Z T : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    (x : X) (f : X → Z) (g : Z → T)
    (hf : ContDiffAt 𝕜 ∞ f x) (hg : ContDiffAt 𝕜 ∞ g (f x)) :
    ContDiffAt 𝕜 ∞ (fun t => g (f t)) x :=
  hg.comp x hf

structure Charts (S U : Type u) (ι : Type v) [TopologicalSpace S]
    [NormedAddCommGroup U] [NormedSpace ℂ U] where
  ch : ι → OpenPartialHomeomorph S U
  cover : ∀ s : S, ∃ i, s ∈ (ch i).source
  hol : ∀ i j s, s ∈ (ch i).target → (ch i).symm s ∈ (ch j).source →
    ContDiffAt ℂ ∞ (fun t => ch j ((ch i).symm t)) s

/-- Right translates of the identity chart supply group coordinates.
The regularity conditions express multiplication and inversion in
these coordinates with arbitrary centers for the output chart. -/
structure LieFrame (G L : Type u) [TopologicalSpace G] [Group G]
    [NormedAddCommGroup L] [NormedSpace ℂ L] where
  e : OpenPartialHomeomorph G L
  one : (1 : G) ∈ e.source
  mulHol : ∀ (g h : G) (x y : L), x ∈ e.target → y ∈ e.target →
    e.symm x * g * e.symm y * h⁻¹ ∈ e.source →
    ContDiffAt ℂ ∞ (fun p : L × L =>
      e (e.symm p.1 * g * e.symm p.2 * h⁻¹)) (x,y)
  invHol : ∀ (g h : G) (x : L), x ∈ e.target →
    (e.symm x * g)⁻¹ * h⁻¹ ∈ e.source →
    ContDiffAt ℂ ∞ (fun t => e ((e.symm t * g)⁻¹ * h⁻¹)) x

/-- Principal bundle in section coordinates. Base charts can be
restricted to the domains of the sections. Smoothness of the
transition functions is specified by `Sections.Smooth` below. -/
structure Sections {S U : Type u} {ι : Type v} [TopologicalSpace S]
    [NormedAddCommGroup U] [NormedSpace ℂ U] (B : Charts S U ι)
    (G P : Type u) [TopologicalSpace G] [Group G] [TopologicalSpace P] where
  proj : P → S
  act : P → G → P
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p g h, act (act p g) h = act p (g * h)
  proj_act : ∀ p g, proj (act p g) = proj p
  sec : ι → S → P
  coord : ι → P → G
  sec_proj : ∀ i s, s ∈ (B.ch i).source → proj (sec i s) = s
  normalized : ∀ i s, s ∈ (B.ch i).source → coord i (sec i s) = 1
  recover : ∀ i p, proj p ∈ (B.ch i).source → act (sec i (proj p)) (coord i p) = p
  equivariant : ∀ i p g, proj p ∈ (B.ch i).source → coord i (act p g) = coord i p * g
  proj_cont : Continuous proj
  act_cont : Continuous (fun p : P × G => act p.1 p.2)
  sec_cont : ∀ i s, s ∈ (B.ch i).source → ContinuousAt (sec i) s
  coord_cont : ∀ i p, proj p ∈ (B.ch i).source → ContinuousAt (coord i) p

variable {S G P Y U V L : Type u} {ι : Type v} {κ : Type w}
  [TopologicalSpace S] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U] [IsScalarTower ℝ ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L]
  {B : Charts S U ι} {K : LieFrame G L} {F : Charts Y V κ}

def actionChart (K : LieFrame G L) (c d : OpenPartialHomeomorph Y V)
    (g : G) (p : L × V) : V := d ((K.e.symm p.1 * g) • c.symm p.2)

def HolAction (K : LieFrame G L) (F : Charts Y V κ) : Prop :=
  ∀ k l (g : G) (x : L) (z : V), x ∈ K.e.target → z ∈ (F.ch k).target →
    (K.e.symm x * g) • (F.ch k).symm z ∈ (F.ch l).source →
    ContDiffAt ℂ ∞ (actionChart K (F.ch k) (F.ch l) g) (x,z)

private lemma action_at (h : HolAction K F) (k l : κ) (g : G) (z : V)
    (hz : z ∈ (F.ch k).target) (hy : g • (F.ch k).symm z ∈ (F.ch l).source) :
    ContDiffAt ℂ ∞ (actionChart K (F.ch k) (F.ch l) g) (K.e 1,z) := by
  apply h k l g (K.e 1) z (K.e.map_source K.one) hz
  simpa only [K.e.left_inv K.one, one_mul] using hy

namespace Sections

variable (D : Sections B G P)

def orbit (Z : Type u) [MulAction G Z] : Setoid (P × Z) where
  r a b := ∃ g : G, b.1 = D.act a.1 g ∧ a.2 = g • b.2
  iseqv := by
    constructor
    · intro a
      exact ⟨1, (D.act_one a.1).symm, (one_smul G a.2).symm⟩
    · rintro a b ⟨g,hp,hy⟩
      refine ⟨g⁻¹, ?_, ?_⟩
      · rw [hp, D.act_mul, mul_inv_cancel, D.act_one]
      · rw [hy, inv_smul_smul]
    · rintro a b c ⟨g,hp,hy⟩ ⟨h,hq,hz⟩
      exact ⟨g * h, by rw [hq, hp, D.act_mul], by rw [hy, hz, mul_smul]⟩

def Total (Z : Type u) [MulAction G Z] := Quotient (D.orbit Z)

def q (a : P × Y) : D.Total Y := Quotient.mk (D.orbit Y) a

instance totalTopology (Z : Type u) [TopologicalSpace Z] [MulAction G Z] :
    TopologicalSpace (D.Total Z) :=
  TopologicalSpace.coinduced (fun a : P × Z => Quotient.mk (D.orbit Z) a) inferInstance

def f : D.Total Y → S :=
  Quotient.lift (s := D.orbit Y) (fun a : P × Y => D.proj a.1) (by
    intro a b h
    change ∃ g : G, b.1 = D.act a.1 g ∧ a.2 = g • b.2 at h
    obtain ⟨g,hg,_⟩ := h
    change D.proj a.1 = D.proj b.1
    rw [hg, D.proj_act])

lemma balanced (p : P) (g : G) (y : Y) :
    D.q (D.act p g,y) = D.q (p,g • y) := by
  symm
  change Quotient.mk (D.orbit Y) (p,g • y) = Quotient.mk (D.orbit Y) (D.act p g,y)
  apply Quotient.sound
  exact ⟨g,rfl,rfl⟩

def representative (x : D.Total Y) : P × Y :=
  Quotient.out (show Quotient (D.orbit Y) from x)

lemma representative_eq (x : D.Total Y) : D.q (D.representative x) = x :=
  Quotient.out_eq (show Quotient (D.orbit Y) from x)

def fiber (i : ι) (x : D.Total Y) : Y :=
  D.coord i (D.representative x).1 • (D.representative x).2

lemma fiber_q (i : ι) (a : P × Y) (ha : D.proj a.1 ∈ (B.ch i).source) :
    D.fiber i (D.q a) = D.coord i a.1 • a.2 := by
  have he : Quotient.mk (D.orbit Y) a =
      Quotient.mk (D.orbit Y) (D.representative (D.q a)) :=
    (D.representative_eq (D.q a)).symm
  have hr : ∃ g : G, (D.representative (D.q a)).1 = D.act a.1 g ∧
      a.2 = g • (D.representative (D.q a)).2 := Quotient.exact he
  obtain ⟨g,hp,hy⟩ := hr
  unfold fiber
  rw [hp, D.equivariant i a.1 g ha, mul_smul, ← hy]

lemma fiber_sec (i : ι) (s : S) (hs : s ∈ (B.ch i).source) (y : Y) :
    D.fiber i (D.q (D.sec i s,y)) = y := by
  have hp : D.proj (D.sec i s) ∈ (B.ch i).source := by
    rw [D.sec_proj i s hs]
    exact hs
  rw [D.fiber_q i (D.sec i s,y) hp]
  change D.coord i (D.sec i s) • y = y
  rw [D.normalized i s hs, one_smul]

lemma reconstruct (i : ι) (x : D.Total Y) (hx : D.f x ∈ (B.ch i).source) :
    D.q (D.sec i (D.f x), D.fiber i x) = x := by
  obtain ⟨a,rfl⟩ : ∃ a : P × Y, D.q a = x := ⟨_,D.representative_eq x⟩
  rw [D.fiber_q i a hx, ← D.balanced]
  change D.q (D.act (D.sec i (D.proj a.1)) (D.coord i a.1),a.2) = D.q a
  rw [D.recover i a.1 hx]

lemma continuous_q : Continuous (fun a : P × Y => D.q a) := by
  rw [continuous_def]
  intro s hs
  exact hs

lemma continuous_f : Continuous (D.f (Y := Y)) := by
  rw [continuous_def]
  intro s hs
  change IsOpen ((fun a : P × Y => D.proj a.1) ⁻¹' s)
  have h : Continuous (fun a : P × Y => D.proj a.1) :=
    D.proj_cont.comp continuous_fst
  exact h.isOpen_preimage _ hs

/-- The fiber coordinate descends continuously on the inverse image
of the section domain. The openness test is the quotient topology test. -/
lemma continuous_fiber (i : ι) (x : D.Total Y) (hx : D.f x ∈ (B.ch i).source) :
    ContinuousAt (D.fiber i) x := by
  let W := (D.f (Y := Y)) ⁻¹' (B.ch i).source
  have hW : IsOpen W := (D.continuous_f (Y := Y)).isOpen_preimage _ (B.ch i).open_source
  have hpre : IsOpen ((fun a : P × Y => D.q a) ⁻¹' W) := hW
  rw [ContinuousAt, tendsto_def]
  intro t ht
  obtain ⟨o,ho,hop,hom⟩ := mem_nhds_iff.mp ht
  have hopen : IsOpen (W ∩ D.fiber i ⁻¹' o) := by
    change IsOpen ((fun a : P × Y => D.q a) ⁻¹' (W ∩ D.fiber i ⁻¹' o))
    rw [isOpen_iff_mem_nhds]
    intro a ha
    change D.q a ∈ W ∧ D.fiber i (D.q a) ∈ o at ha
    have ha' : D.proj a.1 ∈ (B.ch i).source := ha.1
    have ho' : D.coord i a.1 • a.2 ∈ o := by
      rw [← D.fiber_q i a ha']
      exact ha.2
    have h₁ := contChain a (@Prod.fst P Y) (D.coord i)
      continuous_fst.continuousAt (D.coord_cont i a.1 ha')
    have h₂ : ContinuousAt (@Prod.snd P Y) a := continuous_snd.continuousAt
    have hc : ContinuousAt (fun b : P × Y => D.coord i b.1 • b.2) a := h₁.smul h₂
    have hn := (tendsto_def.mp hc) o (hop.mem_nhds ho')
    have ha₀ : a ∈ (fun b : P × Y => D.q b) ⁻¹' W := ha.1
    refine mem_of_superset (inter_mem (hpre.mem_nhds ha₀) hn) ?_
    intro b hb
    change D.q b ∈ W ∧ D.fiber i (D.q b) ∈ o
    refine ⟨hb.1,?_⟩
    rw [D.fiber_q i b hb.1]
    exact hb.2
  exact mem_of_superset (hopen.mem_nhds (show x ∈ W ∩ D.fiber i ⁻¹' o from ⟨hx,hom⟩))
    (fun _ hz => ho hz.2)

def box (i : ι) (c : OpenPartialHomeomorph Y V) :
    OpenPartialHomeomorph (D.Total Y) (U × V) where
  toFun x := (B.ch i (D.f x), c (D.fiber i x))
  invFun t := D.q (D.sec i ((B.ch i).symm t.1), c.symm t.2)
  source := {x | D.f x ∈ (B.ch i).source ∧ D.fiber i x ∈ c.source}
  target := (B.ch i).target ×ˢ c.target
  map_source' := by
    intro x hx
    exact ⟨(B.ch i).map_source hx.1, c.map_source hx.2⟩
  map_target' := by
    intro t ht
    have hs := (B.ch i).map_target ht.1
    constructor
    · change D.proj (D.sec i ((B.ch i).symm t.1)) ∈ (B.ch i).source
      rw [D.sec_proj i _ hs]
      exact hs
    · change D.fiber i (D.q (D.sec i ((B.ch i).symm t.1),c.symm t.2)) ∈ c.source
      rw [D.fiber_sec i _ hs]
      exact c.map_target ht.2
  left_inv' := by
    intro x hx
    change D.q (D.sec i ((B.ch i).symm (B.ch i (D.f x))),
      c.symm (c (D.fiber i x))) = x
    rw [(B.ch i).left_inv hx.1, c.left_inv hx.2]
    exact D.reconstruct i x hx.1
  right_inv' := by
    intro t ht
    have hs := (B.ch i).map_target ht.1
    change (B.ch i (D.proj (D.sec i ((B.ch i).symm t.1))),
      c (D.fiber i (D.q (D.sec i ((B.ch i).symm t.1),c.symm t.2)))) = t
    rw [D.sec_proj i _ hs, D.fiber_sec i _ hs, (B.ch i).right_inv ht.1,
      c.right_inv ht.2]
  open_source := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have h₁ : (D.f (Y := Y)) ⁻¹' (B.ch i).source ∈ 𝓝 x :=
      ((D.continuous_f (Y := Y)).isOpen_preimage _ (B.ch i).open_source).mem_nhds hx.1
    have h₂ := (tendsto_def.mp (D.continuous_fiber i x hx.1)) c.source
      (c.open_source.mem_nhds hx.2)
    exact inter_mem h₁ h₂
  open_target := (B.ch i).open_target.prod c.open_target
  continuousOn_toFun := by
    intro x hx
    have h₁ := contChain x (D.f (Y := Y)) (fun s => B.ch i s)
      (D.continuous_f (Y := Y)).continuousAt ((B.ch i).continuousAt hx.1)
    have h₂ := contChain x (D.fiber i) (fun y => c y)
      (D.continuous_fiber i x hx.1) (c.continuousAt hx.2)
    exact (h₁.prodMk h₂).continuousWithinAt
  continuousOn_invFun := by
    intro t ht
    have h₁ := contChain t (@Prod.fst U V) (fun s => (B.ch i).symm s)
      continuous_fst.continuousAt ((B.ch i).symm.continuousAt ht.1)
    have h₂ := contChain t (@Prod.snd U V) (fun z => c.symm z)
      continuous_snd.continuousAt (c.symm.continuousAt ht.2)
    have h₃ := contChain t (fun p : U × V => (B.ch i).symm p.1) (D.sec i)
      h₁ (D.sec_cont i _ ((B.ch i).map_target ht.1))
    exact (contChain t (fun p : U × V => (D.sec i ((B.ch i).symm p.1),c.symm p.2))
      (fun a : P × Y => D.q a) (h₃.prodMk h₂)
      (D.continuous_q (Y := Y)).continuousAt).continuousWithinAt

lemma box_sec (i : ι) (c : OpenPartialHomeomorph Y V) (s : U) (y : Y)
    (hs : s ∈ (B.ch i).target) :
    D.box i c (D.q (D.sec i ((B.ch i).symm s),y)) = (s,c y) := by
  have h := (B.ch i).map_target hs
  change (B.ch i (D.proj (D.sec i ((B.ch i).symm s))),
    c (D.fiber i (D.q (D.sec i ((B.ch i).symm s),y)))) = (s,c y)
  rw [D.sec_proj i _ h, D.fiber_sec i _ h, (B.ch i).right_inv hs]

def transition (i j : ι) (s : U) : G := D.coord j (D.sec i ((B.ch i).symm s))

def logTransition (K : LieFrame G L) (i j : ι) (s t : U) : L :=
  K.e (D.transition i j t * (D.transition i j s)⁻¹)

def Smooth (K : LieFrame G L) : Prop :=
  ∀ i j s, s ∈ (B.ch i).target → (B.ch i).symm s ∈ (B.ch j).source →
    ContDiffAt ℝ ∞ (D.logTransition K i j s) s

/-- Group component of the principal chart change in the output
chart right translated to the image of the identity section. -/
def groupChange (K : LieFrame G L) (i j : ι) (s : U) (p : U × L) : L :=
  K.e (D.transition i j p.1 * K.e.symm p.2 * (D.transition i j s)⁻¹)

private lemma transition_cont (i j : ι) (s : U) (hi : s ∈ (B.ch i).target)
    (hj : (B.ch i).symm s ∈ (B.ch j).source) : ContinuousAt (D.transition i j) s := by
  have h := (B.ch i).map_target hi
  have h' : D.proj (D.sec i ((B.ch i).symm s)) ∈ (B.ch j).source := by
    rw [D.sec_proj i _ h]
    exact hj
  have hsec := contChain s (fun t => (B.ch i).symm t) (D.sec i)
    ((B.ch i).symm.continuousAt hi) (D.sec_cont i _ h)
  exact contChain s (fun t => D.sec i ((B.ch i).symm t)) (D.coord j)
    hsec (D.coord_cont j _ h')

private lemma neighborhood (K : LieFrame G L) (i j : ι) (s : U)
    (hi : s ∈ (B.ch i).target) (hj : (B.ch i).symm s ∈ (B.ch j).source) :
    ∀ᶠ t in 𝓝 s, t ∈ (B.ch i).target ∧ (B.ch i).symm t ∈ (B.ch j).source ∧
      D.transition i j t * (D.transition i j s)⁻¹ ∈ K.e.source := by
  have hc : ContinuousAt (fun t => D.transition i j t * (D.transition i j s)⁻¹) s :=
    (D.transition_cont i j s hi hj).mul continuousAt_const
  have h₀ : D.transition i j s * (D.transition i j s)⁻¹ ∈ K.e.source := by
    rw [mul_inv_cancel]
    exact K.one
  have h₁ := (B.ch i).open_target.mem_nhds hi
  have h₂ := (tendsto_def.mp ((B.ch i).symm.continuousAt hi)) (B.ch j).source
    ((B.ch j).open_source.mem_nhds hj)
  have h₃ := (tendsto_def.mp hc) K.e.source (K.e.open_source.mem_nhds h₀)
  exact inter_mem h₁ (inter_mem h₂ h₃)

private lemma groupChange_smooth (hs : D.Smooth K) (i j : ι) (s : U)
    (hi : s ∈ (B.ch i).target) (hj : (B.ch i).symm s ∈ (B.ch j).source) :
    ContDiffAt ℝ ∞ (D.groupChange K i j s) (s,K.e 1) := by
  let g := D.transition i j s
  let M := fun p : L × L => K.e (K.e.symm p.1 * g * K.e.symm p.2 * g⁻¹)
  let Q := fun p : U × L => (D.logTransition K i j s p.1,p.2)
  have hM : ContDiffAt ℂ ∞ M (K.e 1,K.e 1) := by
    apply K.mulHol g g _ _ (K.e.map_source K.one) (K.e.map_source K.one)
    simpa only [K.e.left_inv K.one, one_mul, mul_one, mul_inv_cancel] using K.one
  have hM' : ContDiffAt ℝ ∞ M (Q (s,K.e 1)) := by
    have he : Q (s,K.e 1) = (K.e 1,K.e 1) := by simp [Q, logTransition]
    rw [he]
    exact hM.restrict_scalars ℝ
  have h₁ : ContDiffAt ℝ ∞ (@Prod.fst U L) (s,K.e 1) := contDiff_fst.contDiffAt
  have hlog := smoothChain ℝ (s,K.e 1) (@Prod.fst U L)
    (D.logTransition K i j s) h₁ (hs i j s hi hj)
  have hQ : ContDiffAt ℝ ∞ Q (s,K.e 1) := hlog.prodMk contDiff_snd.contDiffAt
  have ht : Tendsto (@Prod.fst U L) (𝓝 (s,K.e 1)) (𝓝 s) := continuous_fst.continuousAt
  have he : D.groupChange K i j s =ᶠ[𝓝 (s,K.e 1)] M ∘ Q := by
    filter_upwards [ht.eventually (D.neighborhood K i j s hi hj)] with t h
    have hcancel : D.transition i j t.1 * (D.transition i j s)⁻¹ * D.transition i j s =
        D.transition i j t.1 := by
      rw [mul_assoc, inv_mul_cancel, mul_one]
    simp only [Function.comp_apply, M, Q, g, logTransition, groupChange,
      K.e.left_inv h.2.2, hcancel]
  exact (hM'.comp (s,K.e 1) hQ).congr_of_eventuallyEq he

private lemma overlap (i j : ι) (c d : OpenPartialHomeomorph Y V) (p : U × V)
    (hp : p ∈ (D.box i c).target) (hq : (D.box i c).symm p ∈ (D.box j d).source) :
    p.1 ∈ (B.ch i).target ∧ p.2 ∈ c.target ∧
      (B.ch i).symm p.1 ∈ (B.ch j).source ∧
      D.transition i j p.1 • c.symm p.2 ∈ d.source := by
  have h : D.proj (D.sec i ((B.ch i).symm p.1)) ∈ (B.ch j).source := hq.1
  have hy : D.fiber j (D.q (D.sec i ((B.ch i).symm p.1),c.symm p.2)) ∈ d.source := hq.2
  rw [D.fiber_q j _ h] at hy
  rw [D.sec_proj i _ ((B.ch i).map_target hp.1)] at h
  exact ⟨hp.1,hp.2,h,hy⟩

lemma change_value (i j : ι) (c d : OpenPartialHomeomorph Y V) (p : U × V)
    (hi : p.1 ∈ (B.ch i).target) (hj : (B.ch i).symm p.1 ∈ (B.ch j).source) :
    D.box j d ((D.box i c).symm p) =
      (B.ch j ((B.ch i).symm p.1),d (D.transition i j p.1 • c.symm p.2)) := by
  have h := D.sec_proj i _ ((B.ch i).map_target hi)
  have h' : D.proj (D.sec i ((B.ch i).symm p.1)) ∈ (B.ch j).source := by
    rw [h]
    exact hj
  change (B.ch j (D.proj (D.sec i ((B.ch i).symm p.1))),
    d (D.fiber j (D.q (D.sec i ((B.ch i).symm p.1),c.symm p.2)))) = _
  rw [D.fiber_q j _ h', h] <;> rfl

private lemma regularChange (hs : D.Smooth K) (hH : HolAction K F)
    (i j : ι) (k l : κ) (p : U × V) (hp : p ∈ (D.box i (F.ch k)).target)
    (hq : (D.box i (F.ch k)).symm p ∈ (D.box j (F.ch l)).source) :
    ContDiffAt ℝ ∞ (fun t => D.box j (F.ch l) ((D.box i (F.ch k)).symm t)) p ∧
    ContDiffAt ℂ ∞ (fun z : V =>
      (D.box j (F.ch l) ((D.box i (F.ch k)).symm (p.1,z))).2) p.2 := by
  obtain ⟨hi,hz,hj,hy⟩ := D.overlap i j (F.ch k) (F.ch l) p hp hq
  let M := actionChart K (F.ch k) (F.ch l) (D.transition i j p.1)
  have hM : ContDiffAt ℂ ∞ M (K.e 1,p.2) := action_at hH k l _ _ hz hy
  constructor
  · let Q := fun t : U × V => (D.logTransition K i j p.1 t.1,t.2)
    have h₁ : ContDiffAt ℝ ∞ (@Prod.fst U V) p := contDiff_fst.contDiffAt
    have hlog := smoothChain ℝ p (@Prod.fst U V) (D.logTransition K i j p.1)
      h₁ (hs i j p.1 hi hj)
    have hQ : ContDiffAt ℝ ∞ Q p := hlog.prodMk contDiff_snd.contDiffAt
    have hM' : ContDiffAt ℝ ∞ M (Q p) := by
      have he : Q p = (K.e 1,p.2) := by simp [Q, logTransition]
      rw [he]
      exact hM.restrict_scalars ℝ
    have hB : ContDiffAt ℝ ∞ (fun t : U × V => B.ch j ((B.ch i).symm t.1)) p :=
      smoothChain ℝ p (@Prod.fst U V) (fun t => B.ch j ((B.ch i).symm t))
        h₁ ((B.hol i j p.1 hi hj).restrict_scalars ℝ)
    have ht : Tendsto (@Prod.fst U V) (𝓝 p) (𝓝 p.1) := continuous_fst.continuousAt
    have he : (fun t => D.box j (F.ch l) ((D.box i (F.ch k)).symm t)) =ᶠ[𝓝 p]
        fun t => (B.ch j ((B.ch i).symm t.1), M (Q t)) := by
      filter_upwards [ht.eventually (D.neighborhood K i j p.1 hi hj)] with t h
      rw [D.change_value i j (F.ch k) (F.ch l) t h.1 h.2.1]
      simp only [M, Q, actionChart, logTransition, K.e.left_inv h.2.2,
        mul_assoc, inv_mul_cancel, mul_one]
    exact (hB.prodMk (hM'.comp p hQ)).congr_of_eventuallyEq he
  · have he : (fun z : V => (D.box j (F.ch l) ((D.box i (F.ch k)).symm (p.1,z))).2) =
        M ∘ (fun z : V => (K.e 1,z)) := by
      funext z
      rw [D.change_value i j (F.ch k) (F.ch l) (p.1,z) hi hj]
      simp only [Function.comp_apply, M, actionChart, K.e.left_inv K.one, one_mul]
    rw [he]
    exact smoothChain ℂ p.2 (fun z : V => (K.e 1,z)) M
      (contDiffAt_const.prodMk contDiff_id.contDiffAt) hM

/-- The section products give an adapted atlas on the actual quotient.
Both orders of every overlap occur in the atlas conditions. -/
def adapted (hs : D.Smooth K) (hH : HolAction K F) :
    C219.Atlas (D.f (Y := Y)) U V (ι × κ) ι where
  base := B.ch
  baseCover := B.cover
  baseHol := by
    intro i j s h
    exact ((B.hol i j s h.1 h.2).differentiableAt (by simp)).differentiableWithinAt
  chart := fun i => D.box i.1 (F.ch i.2)
  baseIndex := Prod.fst
  cover := by
    intro x
    obtain ⟨i,hi⟩ := B.cover (D.f x)
    obtain ⟨k,hk⟩ := F.cover (D.fiber i x)
    exact ⟨(i,k),hi,hk⟩
  above := fun _ _ h => h.1
  projects := fun _ _ _ => rfl
  smoothOverlap := by
    intro i j p h
    exact (D.regularChange hs hH i.1 j.1 i.2 j.2 p h.1 h.2).1.contDiffWithinAt
  holOverlap := by
    intro i j s z h
    exact ((D.regularChange hs hH i.1 j.1 i.2 j.2 (s,z) h.1 h.2).2.differentiableAt
      (by simp)).differentiableWithinAt

/-- Differential of conjugation in the identity chart. -/
def adjoint (K : LieFrame G L) (g : G) : L →L[ℝ] L :=
  fderiv ℝ (fun t => K.e (g * K.e.symm t * g⁻¹)) (K.e 1)

/-- Local one-form presentation of a principal connection. In coordinates
at (s,g) with group velocity given by right translation, the connection
form is Ad(g⁻¹)(aᵢ(s)b + ξ). The second clause is equality of this form
in the two principal frames for every tangent vector (b,ξ). -/
def IsPrincipalConnection (K : LieFrame G L) (a : ι → U → U →L[ℝ] L) : Prop :=
  (∀ i s, s ∈ (B.ch i).target → ContDiffAt ℝ ∞ (a i) s) ∧
  ∀ i j s, s ∈ (B.ch i).target → (B.ch i).symm s ∈ (B.ch j).source →
    ∀ (b : U) (ξ : L),
      a j (B.ch j ((B.ch i).symm s))
          (fderiv ℂ (fun t => B.ch j ((B.ch i).symm t)) s b) +
        fderiv ℝ (D.groupChange K i j s) (s,K.e 1) (b,ξ) =
      adjoint K (D.transition i j s) (a i s b + ξ)

private lemma horizontal {a : ι → U → U →L[ℝ] L} (ha : D.IsPrincipalConnection K a)
    (i j : ι) (s : U) (hi : s ∈ (B.ch i).target)
    (hj : (B.ch i).symm s ∈ (B.ch j).source) (b : U) :
    fderiv ℝ (D.groupChange K i j s) (s,K.e 1) (b,-(a i s b)) =
      -(a j (B.ch j ((B.ch i).symm s))
        (fderiv ℂ (fun t => B.ch j ((B.ch i).symm t)) s b)) := by
  have h := ha.2 i j s hi hj b (-(a i s b))
  rw [add_neg_cancel, map_zero] at h
  have cancel (x y : L) (e : x + y = 0) : y = -x := by
    calc
      y = -x + (x + y) := by rw [← add_assoc, neg_add_cancel, zero_add]
      _ = -x := by rw [e, add_zero]
  exact cancel _ _ h

end Sections

/-- The sign convention comes from the horizontal velocity -aᵢ(b). -/
def tau (K : LieFrame G L) (c : OpenPartialHomeomorph Y V) (z : V) : L →ₗ[ℂ] V :=
  (fderiv ℂ (actionChart K c c 1) (K.e 1,z)).toLinearMap.comp
    ((-(LinearMap.id : L →ₗ[ℂ] L)).prod (0 : L →ₗ[ℂ] V))

def vertical (K : LieFrame G L) (a : ι → U → U →L[ℝ] L)
    (i : ι) (c : OpenPartialHomeomorph Y V) (p : U × V) : U →ₗ[ℝ] V :=
  ((tau K c p.2).restrictScalars ℝ).comp (a i p.1).toLinearMap

private lemma vertical_apply (K : LieFrame G L) (a : ι → U → U →L[ℝ] L)
    (i : ι) (c : OpenPartialHomeomorph Y V) (p : U × V) (b : U) :
    vertical K a i c p b =
      fderiv ℂ (actionChart K c c 1) (K.e 1,p.2) (-(a i p.1 b),0) := rfl

private lemma derivativePair (H : L × V → V) (s : U) (w : L) (z : V)
    (h : DifferentiableAt ℂ H (w,z)) :
    HasFDerivAt (fun t : U × L => (t.1,H (t.2,z)))
      ((ContinuousLinearMap.fst ℝ U L).prod
        (((fderiv ℂ H (w,z)).restrictScalars ℝ).comp
          ((ContinuousLinearMap.snd ℝ U L).prod (0 : U × L →L[ℝ] V)))) (s,w) := by
  have h₀ : HasFDerivAt (fun _ : U × L => z) (0 : U × L →L[ℝ] V) (s,w) :=
    hasFDerivAt_const ..
  exact (ContinuousLinearMap.fst ℝ U L).hasFDerivAt.prodMk
    ((h.hasFDerivAt.restrictScalars ℝ).comp (s,w)
      ((ContinuousLinearMap.snd ℝ U L).hasFDerivAt.prodMk h₀))

/-- Differentiating the action identity before taking Wirtinger
components retains the inhomogeneous term of the overlap law. -/
private lemma derivativeChain (W : U × V → V) (H J : L × V → V)
    (C : U × L → L) (s : U) (w : L) (z : V)
    (h₀ : H (w,z) = z) (h₁ : C (s,w) = w)
    (hW : DifferentiableAt ℝ W (s,z)) (hH : DifferentiableAt ℂ H (w,z))
    (hJ : DifferentiableAt ℂ J (w,W (s,z))) (hC : DifferentiableAt ℝ C (s,w))
    (he : ∀ᶠ t in 𝓝 (s,w), W (t.1,H (t.2,z)) = J (C t,W (s,z)))
    (b : U) (ξ : L) :
    fderiv ℝ W (s,z) (b,fderiv ℂ H (w,z) (ξ,0)) =
      fderiv ℂ J (w,W (s,z)) (fderiv ℝ C (s,w) (b,ξ),0) := by
  have hd : HasFDerivAt W (fderiv ℝ W (s,z)) (s,H (w,z)) := by
    rw [h₀]
    exact hW.hasFDerivAt
  have hj : HasFDerivAt J ((fderiv ℂ J (w,W (s,z))).restrictScalars ℝ)
      (C (s,w),W (s,z)) := by
    rw [h₁]
    exact hJ.hasFDerivAt.restrictScalars ℝ
  have hconst : HasFDerivAt (fun _ : U × L => W (s,z))
      (0 : U × L →L[ℝ] V) (s,w) := hasFDerivAt_const ..
  have left := hd.comp (s,w) (derivativePair H s w z hH)
  have right := hj.comp (s,w) (hC.hasFDerivAt.prodMk hconst)
  have eq := left.unique (right.congr_of_eventuallyEq he)
  exact congrArg (fun T : U × L →L[ℝ] V => T (b,ξ)) eq

private lemma derivativeParts (W : U × V → V) (s : U) (z : V)
    (hW : DifferentiableAt ℝ W (s,z))
    (hz : DifferentiableAt ℂ (fun y => W (s,y)) z) (b : U) (v : V) :
    fderiv ℝ W (s,z) (b,v) =
      fderiv ℝ (fun t => W (t,z)) s b + fderiv ℂ (fun y => W (s,y)) z v := by
  have h₁ : HasFDerivAt (fun _ : U => z) (0 : U →L[ℝ] V) s := hasFDerivAt_const ..
  have h₂ : HasFDerivAt (fun _ : V => s) (0 : V →L[ℝ] U) z := hasFDerivAt_const ..
  have d₁ := hW.hasFDerivAt.comp s ((ContinuousLinearMap.id ℝ U).hasFDerivAt.prodMk h₁)
  have d₂ := hW.hasFDerivAt.comp z (h₂.prodMk (ContinuousLinearMap.id ℝ V).hasFDerivAt)
  have e₁ : fderiv ℝ (fun t => W (t,z)) s b = fderiv ℝ W (s,z) (b,0) :=
    congrArg (fun T : U →L[ℝ] V => T b) d₁.fderiv
  have e₂ : fderiv ℂ (fun y => W (s,y)) z v = fderiv ℝ W (s,z) (0,v) :=
    congrArg (fun T : V →L[ℝ] V => T v) ((hz.hasFDerivAt.restrictScalars ℝ).unique d₂)
  have e : (b,(0 : V)) + (0,v) = (b,v) := Prod.ext (add_zero b) (zero_add v)
  rw [e₁, e₂, ← map_add, e]

namespace Sections

variable (D : Sections B G P)

/-- The quotient map near an arbitrary representative in principal
coordinates centered on its group coordinate. -/
def quotientChart (K : LieFrame G L) (i : ι) (c : OpenPartialHomeomorph Y V)
    (r : P × Y) (t : U × L) : U × V :=
  D.box i c (D.q (D.act (D.sec i ((B.ch i).symm t.1))
    (K.e.symm t.2 * D.coord i r.1),r.2))

lemma projected (hH : HolAction K F) (a : ι → U → U →L[ℝ] L)
    (i : ι) (k : κ) (r : P × Y) (hr : D.q r ∈ (D.box i (F.ch k)).source) (b : U) :
    fderiv ℝ (D.quotientChart K i (F.ch k) r)
        ((D.box i (F.ch k) (D.q r)).1,K.e 1)
        (b,-(a i (D.box i (F.ch k) (D.q r)).1 b)) =
      (b,vertical K a i (F.ch k) (D.box i (F.ch k) (D.q r)) b) := by
  let c := F.ch k
  let p := D.box i c (D.q r)
  have hp : p ∈ (D.box i c).target := (D.box i c).map_source hr
  have hz : p.2 ∈ c.target := hp.2
  have hy : c.symm p.2 = D.coord i r.1 • r.2 :=
    (c.left_inv hr.2).trans (D.fiber_q i r hr.1)
  have hH' : DifferentiableAt ℂ (actionChart K c c 1) (K.e 1,p.2) :=
    (action_at hH k k 1 p.2 hz (by simpa using c.map_target hz)).differentiableAt (by simp)
  have ht : Tendsto (@Prod.fst U L) (𝓝 (p.1,K.e 1)) (𝓝 p.1) := continuous_fst.continuousAt
  have he : D.quotientChart K i c r =ᶠ[𝓝 (p.1,K.e 1)]
      fun t : U × L => (t.1,actionChart K c c 1 (t.2,p.2)) := by
    filter_upwards [(tendsto_def.mp ht) (B.ch i).target
      ((B.ch i).open_target.mem_nhds hp.1)] with t ht'
    unfold quotientChart
    rw [D.balanced, D.box_sec i c t.1 _ ht']
    simp only [actionChart, mul_one, hy, mul_smul]
  have hder := (derivativePair (actionChart K c c 1) p.1 (K.e 1) p.2 hH').congr_of_eventuallyEq he
  exact congrArg (fun T : U × L →L[ℝ] (U × V) => T (b,-(a i p.1 b))) hder.fderiv

private lemma intertwining (K : LieFrame G L) (i j : ι)
    (c d : OpenPartialHomeomorph Y V) (p : U × V) (hp : p ∈ (D.box i c).target)
    (hq : (D.box i c).symm p ∈ (D.box j d).source) :
    ∀ᶠ t in 𝓝 (p.1,K.e 1),
      (D.box j d ((D.box i c).symm (t.1,actionChart K c c 1 (t.2,p.2)))).2 =
        actionChart K d d 1 (D.groupChange K i j p.1 t,
          (D.box j d ((D.box i c).symm p)).2) := by
  obtain ⟨hi,hz,hj,hy⟩ := D.overlap i j c d p hp hq
  have hf : ContinuousAt (@Prod.fst U L) (p.1,K.e 1) := continuous_fst.continuousAt
  have hs : ContinuousAt (@Prod.snd U L) (p.1,K.e 1) := continuous_snd.continuousAt
  have ht : Tendsto (@Prod.fst U L) (𝓝 (p.1,K.e 1)) (𝓝 p.1) := hf
  have hu := contChain (p.1,K.e 1) (@Prod.snd U L) (fun z => K.e.symm z) hs
    (K.e.symm.continuousAt (K.e.map_source K.one))
  have htrans := contChain (p.1,K.e 1) (@Prod.fst U L) (D.transition i j) hf
    (D.transition_cont i j p.1 hi hj)
  have hyconst : ContinuousAt (fun _ : U × L => c.symm p.2) (p.1,K.e 1) :=
    continuousAt_const
  have hgconst : ContinuousAt (fun _ : U × L => (D.transition i j p.1)⁻¹)
      (p.1,K.e 1) := continuousAt_const
  have hc : ContinuousAt (fun t : U × L => K.e.symm t.2 • c.symm p.2) (p.1,K.e 1) :=
    hu.smul hyconst
  have hg : ContinuousAt (fun t : U × L => D.transition i j t.1 * K.e.symm t.2 *
      (D.transition i j p.1)⁻¹) (p.1,K.e 1) :=
    (htrans.mul hu).mul hgconst
  have hc₀ : K.e.symm (K.e 1) • c.symm p.2 ∈ c.source := by
    rw [K.e.left_inv K.one, one_smul]
    exact c.map_target hz
  have hg₀ : D.transition i j p.1 * K.e.symm (K.e 1) *
      (D.transition i j p.1)⁻¹ ∈ K.e.source := by
    rw [K.e.left_inv K.one, mul_one, mul_inv_cancel]
    exact K.one
  filter_upwards [ht.eventually (D.neighborhood K i j p.1 hi hj),
    (tendsto_def.mp hc) c.source (c.open_source.mem_nhds hc₀),
    (tendsto_def.mp hg) K.e.source (K.e.open_source.mem_nhds hg₀)] with t h hc' hg'
  change K.e.symm t.2 • c.symm p.2 ∈ c.source at hc'
  change D.transition i j t.1 * K.e.symm t.2 * (D.transition i j p.1)⁻¹ ∈ K.e.source at hg'
  rw [D.change_value i j c d (t.1,actionChart K c c 1 (t.2,p.2)) h.1 h.2.1,
    D.change_value i j c d p hi hj]
  simp only [actionChart, groupChange, mul_one]
  rw [c.left_inv hc', d.left_inv hy, K.e.left_inv hg']
  simp only [mul_smul, inv_smul_smul]

lemma realLaw (hs : D.Smooth K) (hH : HolAction K F)
    {a : ι → U → U →L[ℝ] L} (ha : D.IsPrincipalConnection K a)
    (i j : ι × κ) (x : D.Total Y)
    (hi : x ∈ (D.box i.1 (F.ch i.2)).source)
    (hj : x ∈ (D.box j.1 (F.ch j.2)).source) (b : U) :
    vertical K a j.1 (F.ch j.2) (D.box j.1 (F.ch j.2) x)
        ((D.adapted hs hH).baseJac i j x b) =
      (D.adapted hs hH).baseVariation i j x b +
        (D.adapted hs hH).fiberJac i j x
          (vertical K a i.1 (F.ch i.2) (D.box i.1 (F.ch i.2) x) b) := by
  let c := F.ch i.2
  let d := F.ch j.2
  let p := D.box i.1 c x
  let q := D.box j.1 d x
  let W := fun t : U × V => (D.box j.1 d ((D.box i.1 c).symm t)).2
  have hp : p ∈ (D.box i.1 c).target := (D.box i.1 c).map_source hi
  have hb : (D.box i.1 c).symm p = x := (D.box i.1 c).left_inv hi
  have hq : (D.box i.1 c).symm p ∈ (D.box j.1 d).source := by
    rw [hb]
    exact hj
  obtain ⟨h₁,h₂,h₃,_⟩ := D.overlap i.1 j.1 c d p hp hq
  have hreg := D.regularChange hs hH i.1 j.1 i.2 j.2 p hp hq
  have hW : ContDiffAt ℝ ∞ W p := contDiff_snd.contDiffAt.comp p hreg.1
  have hw : DifferentiableAt ℝ W (p.1,p.2) := hW.differentiableAt (by simp)
  have hz : DifferentiableAt ℂ (fun y => W (p.1,y)) p.2 :=
    hreg.2.differentiableAt (by simp)
  have hzy : W p ∈ d.target := ((D.box j.1 d).map_source hq).2
  have hu := (action_at hH i.2 i.2 1 p.2 h₂
    (by simpa using c.map_target h₂)).differentiableAt (by simp)
  have hv := (action_at hH j.2 j.2 1 (W p) hzy
    (by simpa using d.map_target hzy)).differentiableAt (by simp)
  have h₀ : actionChart K c c 1 (K.e 1,p.2) = p.2 := by
    simp only [actionChart, K.e.left_inv K.one, mul_one, one_smul, c.right_inv h₂]
  have h₄ : D.groupChange K i.1 j.1 p.1 (p.1,K.e 1) = K.e 1 := by
    simp [groupChange, K.e.left_inv K.one]
  have he := derivativeChain W (actionChart K c c 1) (actionChart K d d 1)
    (D.groupChange K i.1 j.1 p.1) p.1 (K.e 1) p.2 h₀ h₄ hw hu hv
    ((D.groupChange_smooth hs i.1 j.1 p.1 h₁ h₃).differentiableAt (by simp))
    (D.intertwining K i.1 j.1 c d p hp hq) b (-(a i.1 p.1 b))
  rw [D.horizontal ha i.1 j.1 p.1 h₁ h₃ b] at he
  have e₁ : q.1 = B.ch j.1 ((B.ch i.1).symm p.1) := by
    have e := D.change_value i.1 j.1 c d p h₁ h₃
    rw [hb] at e
    exact congrArg Prod.fst e
  have e₂ : q.2 = W p := congrArg (fun y => (D.box j.1 d y).2) hb.symm
  change vertical K a j.1 d q
      (fderiv ℂ (fun t => B.ch j.1 ((B.ch i.1).symm t)) p.1 b) =
    fderiv ℝ (fun t => W (t,p.2)) p.1 b +
      fderiv ℂ (fun z => W (p.1,z)) p.2 (vertical K a i.1 c p b)
  rw [← derivativeParts W p.1 p.2 hw hz b (vertical K a i.1 c p b),
    vertical_apply K a j.1 d q, e₁, e₂]
  exact he.symm

end Sections

/- The two components are stored in the unconjugated model. Their
scalar laws give complex-linear maps on U and Conj U respectively. -/

def anti (R : U →ₗ[ℝ] V) : U →ₗ[ℝ] V := R - holReal R

private lemma positive_formula (R : U →ₗ[ℝ] V) (b : U) :
    holReal R b = (2 : ℂ)⁻¹ • (R b - Complex.I • R (Complex.I • b)) := by
  change (2 : ℝ)⁻¹ • (R b - Complex.I • R (Complex.I • b)) = _
  have h : (((2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by norm_num
  rw [← AdaptedLifts.cast_smul ((2 : ℝ)⁻¹), h]

private lemma negative_formula (R : U →ₗ[ℝ] V) (b : U) :
    anti R b = (2 : ℂ)⁻¹ • (R b + Complex.I • R (Complex.I • b)) := by
  change R b - holReal R b = _
  rw [positive_formula]
  apply sub_eq_iff_eq_add.mpr
  have h : (R b + Complex.I • R (Complex.I • b)) +
      (R b - Complex.I • R (Complex.I • b)) = R b + R b := by abel
  rw [← smul_add, h, ← two_smul ℂ (R b), smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

private lemma positive_I (R : U →ₗ[ℝ] V) (b : U) :
    holReal R (Complex.I • b) = Complex.I • holReal R b := by
  rw [positive_formula, positive_formula, AdaptedLifts.i_twice, map_neg, smul_neg,
    sub_neg_eq_add, smul_comm Complex.I ((2 : ℂ)⁻¹), smul_sub,
    AdaptedLifts.i_twice, sub_neg_eq_add, add_comm]

private lemma negative_I (R : U →ₗ[ℝ] V) (b : U) :
    anti R (Complex.I • b) = -(Complex.I • anti R b) := by
  rw [negative_formula, negative_formula, AdaptedLifts.i_twice, map_neg, smul_neg,
    smul_comm Complex.I ((2 : ℂ)⁻¹), smul_add Complex.I, AdaptedLifts.i_twice,
    ← smul_neg ((2 : ℂ)⁻¹)]
  congr 1
  abel

private lemma negative_smul (R : U →ₗ[ℝ] V) (z : ℂ) (b : U) :
    anti R (z • b) = starRingEnd ℂ z • anti R b := by
  rw [AdaptedLifts.expand_scalar z b, map_add, map_smul, map_smul, negative_I,
    AdaptedLifts.expand_scalar (starRingEnd ℂ z) (anti R b)]
  simp

def holBlock (R : U →ₗ[ℝ] V) : U →ₗ[ℂ] V where
  toFun := holReal R
  map_add' x y := map_add (holReal R) x y
  map_smul' z b := by
    change holReal R (z • b) = z • holReal R b
    rw [AdaptedLifts.expand_scalar z b, map_add, map_smul, map_smul, positive_I]
    exact (AdaptedLifts.expand_scalar z (holReal R b)).symm

def mixedBlock (R : U →ₗ[ℝ] V) : Conj U →ₗ[ℂ] V where
  toFun b := anti R (unbarVector b)
  map_add' b d := map_add (anti R) (unbarVector b) (unbarVector d)
  map_smul' z b := by
    change anti R (starRingEnd ℂ z • unbarVector b) = z • anti R (unbarVector b)
    rw [negative_smul]
    simp

def blocks (R : U →ₗ[ℝ] V) : HolPart U V × BarPart U V :=
  (⟨(LinearMap.id : U →ₗ[ℂ] U).prod (holBlock R), fun _ => rfl⟩,
   ⟨((LinearMap.inr ℂ U V).comp (mixedBlock R)).prod
      (LinearMap.id : Conj U →ₗ[ℂ] Conj U), fun _ => rfl, fun _ => rfl⟩)

private lemma splitAction (T : L →ₗ[ℂ] V) (A : U →ₗ[ℝ] L) (b : U) :
    holReal ((T.restrictScalars ℝ).comp A) b = T (holReal A b) ∧
    anti ((T.restrictScalars ℝ).comp A) b = T (anti A b) := by
  constructor
  · rw [positive_formula, positive_formula, map_smul T, map_sub T, map_smul T] <;> rfl
  · rw [negative_formula, negative_formula, map_smul T, map_add T, map_smul T] <;> rfl

private lemma polarLaw (R T : U →ₗ[ℝ] V) (B₀ : U →L[ℂ] U)
    (J : V →L[ℂ] V) (N : U →L[ℝ] V)
    (h : ∀ b, T (B₀ b) = N b + J (R b)) (b : U) :
    holReal T (B₀ b) = J (holReal R b) +
      (2 : ℂ)⁻¹ • (N b - Complex.I • N (Complex.I • b)) ∧
    anti T (B₀ b) = J (anti R b) +
      (2 : ℂ)⁻¹ • (N b + Complex.I • N (Complex.I • b)) := by
  have hi := h (Complex.I • b)
  rw [map_smul B₀] at hi
  constructor
  · rw [positive_formula, positive_formula, h b, hi, smul_add Complex.I,
      add_sub_add_comm, smul_add, map_smul J, map_sub J, map_smul J]
    exact add_comm _ _
  · rw [negative_formula, negative_formula, h b, hi, smul_add Complex.I,
      add_add_add_comm, smul_add ((2 : ℂ)⁻¹), map_smul J, map_add J, map_smul J]
    exact add_comm _ _

/-- The infinitesimal action is jointly holomorphic in the fiber point
and Lie algebra parameter, as used in Lemma 2.30. -/
private lemma tau_smooth (hH : HolAction K F) (k : κ) (z : V)
    (hz : z ∈ (F.ch k).target) (ξ : L) :
    ContDiffAt ℂ ∞ (fun p : V × L => tau K (F.ch k) p.1 p.2) (z,ξ) := by
  have h := action_at hH k k 1 z hz (by simpa using (F.ch k).map_target hz)
  have hd : ContDiffAt ℂ ∞ (fderiv ℂ (actionChart K (F.ch k) (F.ch k) 1))
      (K.e 1,z) := h.fderiv_right (by simp)
  have h₁ : ContDiffAt ℂ ∞ (fun p : V × L => (K.e 1,p.1)) (z,ξ) :=
    contDiffAt_const.prodMk contDiff_fst.contDiffAt
  have h₂ : ContDiffAt ℂ ∞ (fun p : V × L => (-p.2,(0 : V))) (z,ξ) :=
    contDiff_snd.contDiffAt.neg.prodMk contDiffAt_const
  exact (hd.comp (z,ξ) h₁).clm_apply h₂

private lemma rotateSmooth {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] (x : W) :
    ContDiffAt ℝ ∞ (fun y : W => Complex.I • y) x := by
  have h : ContDiffAt ℂ ∞ (fun y : W => Complex.I • y) x :=
    (show ContDiffAt ℂ ∞ (fun _ : W => Complex.I) x from contDiffAt_const).smul
      contDiff_id.contDiffAt
  exact h.restrict_scalars ℝ

/-- Smoothness of both components under simultaneous variation of the
point and the input tangent vector. -/
private lemma smoothParts {T : Type u} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (hH : HolAction K F) (a : ι → U → U →L[ℝ] L)
    (i : ι) (k : κ) (x : T) (f : T → U × V) (d : T → U)
    (hf : ContDiffAt ℝ ∞ f x) (hd : ContDiffAt ℝ ∞ d x)
    (ha : ContDiffAt ℝ ∞ (a i) (f x).1) (hz : (f x).2 ∈ (F.ch k).target) :
    ContDiffAt ℝ ∞ (fun t => holReal (vertical K a i (F.ch k) (f t)) (d t)) x ∧
    ContDiffAt ℝ ∞ (fun t => anti (vertical K a i (F.ch k) (f t)) (d t)) x := by
  let R := vertical K a i (F.ch k)
  have hf₁ := smoothChain ℝ x f (@Prod.fst U V) hf contDiff_fst.contDiffAt
  have hf₂ := smoothChain ℝ x f (@Prod.snd U V) hf contDiff_snd.contDiffAt
  have hA := smoothChain ℝ x (fun t => (f t).1) (a i) hf₁ ha
  have hr (g : T → U) (hg : ContDiffAt ℝ ∞ g x) :
      ContDiffAt ℝ ∞ (fun t => R (f t) (g t)) x := by
    exact smoothChain ℝ x (fun t => ((f t).2,a i (f t).1 (g t)))
      (fun q : V × L => tau K (F.ch k) q.1 q.2)
      (hf₂.prodMk (hA.clm_apply hg))
      ((tau_smooth hH k (f x).2 hz (a i (f x).1 (g x))).restrict_scalars ℝ)
  have hv := hr d hd
  have hi := hr (fun t => Complex.I • d t)
    (smoothChain ℝ x d (fun y : U => Complex.I • y) hd (rotateSmooth (d x)))
  have hw := smoothChain ℝ x (fun t => R (f t) (Complex.I • d t))
    (fun y : V => Complex.I • y) hi (rotateSmooth (R (f x) (Complex.I • d x)))
  have hpos : ContDiffAt ℝ ∞ (fun t => holReal (R (f t)) (d t)) x :=
    (show ContDiffAt ℝ ∞ (fun _ : T => (2 : ℝ)⁻¹) x from contDiffAt_const).smul
      (hv.sub hw)
  exact ⟨hpos, hv.sub hpos⟩

private lemma regularBlocks (hH : HolAction K F) (a : ι → U → U →L[ℝ] L)
    (i : ι) (k : κ) (p : U × V) (ha : ContDiffAt ℝ ∞ (a i) p.1)
    (hz : p.2 ∈ (F.ch k).target) (b : U) :
    ContDiffAt ℝ ∞ (fun t => holReal (vertical K a i (F.ch k) t) b) p ∧
    ContDiffAt ℝ ∞ (fun t => anti (vertical K a i (F.ch k) t) b) p ∧
    ContDiffAt ℂ ∞ (fun z => holReal (vertical K a i (F.ch k) (p.1,z)) b) p.2 ∧
    ContDiffAt ℂ ∞ (fun z => anti (vertical K a i (F.ch k) (p.1,z)) b) p.2 ∧
    ContDiffAt ℝ ∞ (fun t : (U × V) × U =>
      holReal (vertical K a i (F.ch k) t.1) t.2) (p,b) ∧
    ContDiffAt ℝ ∞ (fun t : (U × V) × U =>
      anti (vertical K a i (F.ch k) t.1) t.2) (p,b) := by
  have hfixed := smoothParts hH a i k p (fun t => t) (fun _ => b)
    contDiff_id.contDiffAt contDiffAt_const ha hz
  have hjoint := smoothParts hH a i k (p,b) (@Prod.fst (U × V) U) (@Prod.snd (U × V) U)
    contDiff_fst.contDiffAt contDiff_snd.contDiffAt ha hz
  have ht (ξ : L) : ContDiffAt ℂ ∞ (fun z => tau K (F.ch k) z ξ) p.2 := by
    have hpair : ContDiffAt ℂ ∞ (fun z : V => (z,ξ)) p.2 :=
      contDiff_id.contDiffAt.prodMk contDiffAt_const
    exact smoothChain ℂ p.2 (fun z : V => (z,ξ))
      (fun q : V × L => tau K (F.ch k) q.1 q.2)
      hpair (tau_smooth hH k p.2 hz ξ)
  refine ⟨hfixed.1, hfixed.2, ?_, ?_, hjoint.1, hjoint.2⟩
  · have he : (fun z => holReal (vertical K a i (F.ch k) (p.1,z)) b) =
        fun z => tau K (F.ch k) z (holReal (a i p.1).toLinearMap b) := by
      funext z
      exact (splitAction (tau K (F.ch k) z) (a i p.1).toLinearMap b).1
    rw [he]
    exact ht _
  · have he : (fun z => anti (vertical K a i (F.ch k) (p.1,z)) b) =
        fun z => tau K (F.ch k) z (anti (a i p.1).toLinearMap b) := by
      funext z
      exact (splitAction (tau K (F.ch k) z) (a i p.1).toLinearMap b).2
    rw [he]
    exact ht _

def mainValue (r : HolPart U V × BarPart U V) (b : U) : V := (r.1.val b).2

def mixedValue (r : HolPart U V × BarPart U V) (b : U) : V :=
  (r.2.val (toConj b)).1.2

section AtlasConditions

variable {X : Type u} [TopologicalSpace X] {f : X → S}

/-- Chartwise smoothness, fiber holomorphy and the two affine overlap
laws. The shifts are derivatives of the adapted atlas, and the
antiholomorphic output is recorded in the unconjugated model. -/
def Compatible (Z : C219.Atlas f U V ι κ)
    (r : ι → U × V → HolPart U V × BarPart U V) : Prop :=
  (∀ i (p : U × V), p ∈ (Z.chart i).target → ∀ b : U,
    ContDiffAt ℝ ∞ (fun t => mainValue (r i t) b) p ∧
    ContDiffAt ℝ ∞ (fun t => mixedValue (r i t) b) p ∧
    ContDiffAt ℂ ∞ (fun z => mainValue (r i (p.1,z)) b) p.2 ∧
    ContDiffAt ℂ ∞ (fun z => mixedValue (r i (p.1,z)) b) p.2 ∧
    ContDiffAt ℝ ∞ (fun t : (U × V) × U => mainValue (r i t.1) t.2) (p,b) ∧
    ContDiffAt ℝ ∞ (fun t : (U × V) × U => mixedValue (r i t.1) t.2) (p,b)) ∧
  ∀ (i j : ι) (x : ↥((Z.chart i).source ∩ (Z.chart j).source)) (b : U),
    mainValue (r j (Z.chart j x.val)) (Z.baseJac i j x.val b) =
      Z.fiberJac i j x.val (mainValue (r i (Z.chart i x.val)) b) + Z.shift10 i j x b ∧
    mixedValue (r j (Z.chart j x.val)) (Z.baseJac i j x.val b) =
      Z.fiberJac i j x.val (mixedValue (r i (Z.chart i x.val)) b) + Z.shift01 i j x b

def Relative10 (Z : C219.Atlas f U V ι κ) (m : ι → U × V → Full10 U V) : Prop :=
  Compatible Z (fun i t => separate10 U V (m i t))

def Mixed01 (Z : C219.Atlas f U V ι κ) (m : ι → U × V → Full01 U V) : Prop :=
  Compatible Z (fun i t => separate01 U V (m i t))

end AtlasConditions

/-- The (1,0) component of the complexified real horizontal splitting. -/
def lift10 (K : LieFrame G L) (F : Charts Y V κ) (a : ι → U → U →L[ℝ] L)
    (i : ι × κ) (t : U × V) : Full10 U V :=
  (separate10 U V).symm (blocks (vertical K a i.1 (F.ch i.2) t))

/-- The (0,1) component of the same real horizontal splitting. -/
def lift01 (K : LieFrame G L) (F : Charts Y V κ) (a : ι → U → U →L[ℝ] L)
    (i : ι × κ) (t : U × V) : Full01 U V :=
  (separate01 U V).symm (blocks (vertical K a i.1 (F.ch i.2) t))

def conjugate (m : ι → U × V → Full10 U V) (i : ι) (t : U × V) : Full01 U V :=
  (separate01 U V).symm (separate10 U V (m i t))

def dolbeault (m : ι → U × V → Full01 U V) (i : ι) (t : U × V) : BarPart U V :=
  (separate01 U V (m i t)).2

/-- In a coordinate direction b the two arguments of tau are the
coefficients Aᵢ and Bᵢ-bar of the local section form in the paper. -/
def SectionFormulas (K : LieFrame G L) (F : Charts Y V κ)
    (a : ι → U → U →L[ℝ] L) : Prop :=
  ∀ (i : ι × κ) (t : U × V) (b : U),
    let u := tau K (F.ch i.2) t.2 (holReal (a i.1 t.1).toLinearMap b)
    let v := tau K (F.ch i.2) t.2 (anti (a i.1 t.1).toLinearMap b)
    (lift10 K F a i t).val b = ((b,u),toConj ((0 : U),v)) ∧
    (lift01 K F a i t).val (toConj b) = (((0 : U),v),toConj (b,u))

private lemma sectionFormulas (K : LieFrame G L) (F : Charts Y V κ)
    (a : ι → U → U →L[ℝ] L) : SectionFormulas K F a := by
  intro i t b
  have h := splitAction (tau K (F.ch i.2) t.2) (a i.1 t.1).toLinearMap b
  exact ⟨congrArg₂ (fun u v : V => ((b,u),toConj ((0 : U),v))) h.1 h.2,
    congrArg₂ (fun v u : V => (((0 : U),v),toConj (b,u))) h.2 h.1⟩

private lemma compatibleBlocks (D : Sections B G P) (hs : D.Smooth K)
    (hH : HolAction K F) {a : ι → U → U →L[ℝ] L} (ha : D.IsPrincipalConnection K a) :
    Compatible (D.adapted hs hH)
      (fun i t => blocks (vertical K a i.1 (F.ch i.2) t)) := by
  constructor
  · intro i p hp b
    exact regularBlocks hH a i.1 i.2 p (ha.1 i.1 p.1 hp.1) hp.2 b
  · intro i j x b
    let Z := D.adapted hs hH
    exact polarLaw (vertical K a i.1 (F.ch i.2) (Z.chart i x.val))
      (vertical K a j.1 (F.ch j.2) (Z.chart j x.val))
      (Z.baseJac i j x.val) (Z.fiberJac i j x.val) (Z.baseVariation i j x.val)
      (D.realLaw hs hH ha i j x.val x.property.1 x.property.2) b

/-- The right-translated principal horizontal vector has a quotient
image depending only on the associated point. The equality holds for
every representative in each chart containing that point. -/
def Descends (D : Sections B G P) (K : LieFrame G L) (F : Charts Y V κ)
    (Z : C219.Atlas (D.f (Y := Y)) U V (ι × κ) ι) (a : ι → U → U →L[ℝ] L) : Prop :=
  ∀ (i : ι × κ) (r : P × Y), D.q r ∈ (Z.chart i).source → ∀ b : U,
    fderiv ℝ (D.quotientChart K i.1 (F.ch i.2) r)
        ((Z.chart i (D.q r)).1,K.e 1) (b,-(a i.1 (Z.chart i (D.q r)).1 b)) =
      (b,vertical K a i.1 (F.ch i.2) (Z.chart i (D.q r)) b)

/-- Compatibility and conjugacy in the associated product atlas.
The second lift witnesses the lifting condition for the Dolbeault
operator induced by the conjugate of the first lift. -/
theorem compatibleConjugateLifts (D : Sections B G P) (K : LieFrame G L)
    (F : Charts Y V κ) (hs : D.Smooth K) (hH : HolAction K F) :
    ∃ Z : C219.Atlas (D.f (Y := Y)) U V (ι × κ) ι,
      Z.base = B.ch ∧ Z.baseIndex = Prod.fst ∧
      Z.chart = (fun i => D.box i.1 (F.ch i.2)) ∧
      (∀ (p : P) (g : G) (y : Y), D.q (D.act p g,y) = D.q (p,g • y)) ∧
      ∀ a : ι → U → U →L[ℝ] L, D.IsPrincipalConnection K a →
        Descends D K F Z a ∧ SectionFormulas K F a ∧
        Relative10 Z (lift10 K F a) ∧ Mixed01 Z (lift01 K F a) ∧
        conjugate (lift10 K F a) = lift01 K F a ∧
        (∀ (i : ι × κ) (t : U × V) (b : U),
          (lift01 K F a i t).val (toConj b) =
            (unbarVector ((lift10 K F a i t).val b).2,
             toConj ((lift10 K F a i t).val b).1)) ∧
        ∃ m : ι × κ → U × V → Full01 U V,
          m = lift01 K F a ∧ Mixed01 Z m ∧
          dolbeault m = dolbeault (conjugate (lift10 K F a)) := by
  refine ⟨D.adapted hs hH, rfl, rfl, rfl, D.balanced, ?_⟩
  intro a ha
  have h := compatibleBlocks D hs hH ha
  have h₁ : Relative10 (D.adapted hs hH) (lift10 K F a) := by
    simpa only [Relative10, lift10, Equiv.apply_symm_apply] using h
  have h₂ : Mixed01 (D.adapted hs hH) (lift01 K F a) := by
    simpa only [Mixed01, lift01, Equiv.apply_symm_apply] using h
  have he : conjugate (lift10 K F a) = lift01 K F a := by
    funext i t
    unfold conjugate lift10 lift01
    rw [Equiv.apply_symm_apply]
  refine ⟨?_, sectionFormulas K F a, h₁, h₂, he, ?_, ⟨lift01 K F a,rfl,h₂,?_⟩⟩
  · intro i r hr b
    exact D.projected hH a i.1 i.2 r hr b
  · intro i t b
    rfl
  · rw [he]

end NzLean.DifferentialGeometry.AssociatedAtlasConjugateLifts

end
