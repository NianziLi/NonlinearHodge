import ComplexFiberBundle.Geometry.AssociatedBundles.InfinitesimalFieldAction

noncomputable section
open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
open NzLean.ComplexGeometry.AssociatedBundle (HolomorphicAction coeff01)
open NzLean.HolomorphicConnections.AssociatedLiftChartChange (td td_comp td_pair)
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.ComplexGeometry.Theorem237
universe u
variable {R S G Y : ComplexManifold.{u}}
variable [Group G.carrier]
variable {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/- Finite-dimensional holomorphic fields are detected by evaluations. -/

def observe (Y : ComplexManifold.{u}) (f : Y.carrier → Y.model) (y : Y.carrier) :
    HField Y →ₗ[ℂ] Y.model where
  toFun w := td (modelI Y) 𝓘(ℂ,Y.model) f y (w.val y)
  map_add' a b := map_add (td (modelI Y) 𝓘(ℂ,Y.model) f y) (a.val y) (b.val y)
  map_smul' c a := map_smul (td (modelI Y) 𝓘(ℂ,Y.model) f y) c (a.val y)

def probe (Y : ComplexManifold.{u}) (f : Y.carrier → Y.model) (y : Y.carrier)
    (L : Y.model →ₗ[ℂ] ℂ) : HField Y →ₗ[ℂ] ℂ := L.comp (observe Y f y)

theorem all_tests (d : FiniteDimensional ℂ (HField Y))
    (H : Submodule ℂ (Module.Dual ℂ (HField Y)))
    (valid : ∀ y L, probe Y (encode Y y) y L ∈ H)
    (L : Module.Dual ℂ (HField Y)) : L ∈ H := by
  letI : FiniteDimensional ℂ (HField Y) := d
  have ann : H.dualCoannihilator = ⊥ := by
    refine H.dualCoannihilator.eq_bot_iff.mpr ?_
    intro w hw
    apply Subtype.ext
    funext y
    have hz : td (modelI Y) 𝓘(ℂ,Y.model) (encode Y y) y (w.val y) = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro l
      exact (Submodule.mem_dualCoannihilator w).mp hw
        (probe Y (encode Y y) y l) (valid y l)
    have e := chart_cancel Y y (w.val y)
    rw [hz,map_zero] at e
    exact e.symm
  have top : H = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := H),ann,
      Submodule.dualAnnihilator_bot]
  rw [top]
  exact Submodule.mem_top

theorem encode_near (Y : ComplexManifold.{u}) (y : Y.carrier) :
    ∀ᶠ z in 𝓝 y, MDifferentiableAt (modelI Y) 𝓘(ℂ,Y.model) (encode Y y) z := by
  filter_upwards [(chartAt Y.model y).open_source.mem_nhds
    (mem_chart_source Y.model y)] with z hz
  exact encode_hol Y hz

def JointHol (S Y : ComplexManifold.{u}) (a : S.model → Y.carrier → Y.model)
    (x : S.model) : Prop :=
  ∀ (q : Y.model → Y.carrier) (t : Y.model), Plot Y q t →
    ∀ f : Y.carrier → Y.model,
      (∀ᶠ y in 𝓝 (q t), MDifferentiableAt (modelI Y) 𝓘(ℂ,Y.model) f y) →
      DifferentiableAt ℂ (fun z : S.model × Y.model =>
        td (modelI Y) 𝓘(ℂ,Y.model) f (q z.2) (a z.1 (q z.2))) (x,t)

theorem joint_fiber {a : S.model → Y.carrier → Y.model} {x : S.model}
    (ha : JointHol S Y a x) : a x ∈ holoFields Y := by
  intro q t hq f hf
  have c : DifferentiableAt ℂ (fun _ : Y.model => x) t := by
    apply differentiableAt_const
  have h : DifferentiableAt ℂ (fun u : Y.model => (x,u)) t :=
    c.prodMk differentiableAt_id
  exact (ha q t hq f hf).comp t h

theorem joint_congr {a b : S.model → Y.carrier → Y.model} {x : S.model}
    (e : a =ᶠ[𝓝 x] b) (hb : JointHol S Y b x) : JointHol S Y a x := by
  intro q t hq f hf
  apply (hb q t hq f hf).congr_of_eventuallyEq
  have he : ∀ᶠ z in 𝓝 x, a z = b z := e
  filter_upwards [fst_near he t] with z hz
  rw [hz]

theorem expand_observation [FiniteDimensional ℂ (HField Y)]
    (f : Y.carrier → Y.model) (y : Y.carrier) (w : HField Y) :
    observe Y f y w = ∑ i, (Module.finBasis ℂ (HField Y)).coord i w •
      observe Y f y (Module.finBasis ℂ (HField Y) i) := by
  let b := Module.finBasis ℂ (HField Y)
  have hw : (∑ i, b.coord i w • b i) = w := b.sum_repr w
  have e := congrArg (observe Y f y) hw
  rw [map_sum] at e
  simp only [map_smul] at e
  exact e.symm

theorem jointHol_iff (d : FiniteDimensional ℂ (HField Y))
    (a : S.model → HField Y) (x : S.model) :
    JointHol S Y (fun z => (a z).val) x ↔
      ∀ L : HField Y →ₗ[ℂ] ℂ, DifferentiableAt ℂ (fun z => L (a z)) x := by
  letI : FiniteDimensional ℂ (HField Y) := d
  constructor
  · intro h L
    let H : Submodule ℂ (Module.Dual ℂ (HField Y)) := {
      carrier := {l | DifferentiableAt ℂ (fun z => l (a z)) x}
      zero_mem' := by
        change DifferentiableAt ℂ (fun _ : S.model => (0 : ℂ)) x
        apply differentiableAt_const
      add_mem' := by
        intro l m hl hm
        change DifferentiableAt ℂ (fun z => l (a z)) x at hl
        change DifferentiableAt ℂ (fun z => m (a z)) x at hm
        exact hl.add hm
      smul_mem' := by
        intro c l hl
        change DifferentiableAt ℂ (fun z => l (a z)) x at hl
        exact hl.const_smul c }
    refine all_tests d H ?_ L
    intro y l
    have hp : Plot Y (fun _ => y) (0 : Y.model) :=
      Eventually.of_forall fun _ => mdifferentiableAt_const
    have e := h (fun _ => y) 0 hp (encode Y y) (encode_near Y y)
    have c : DifferentiableAt ℂ (fun _ : S.model => (0 : Y.model)) x := by
      apply differentiableAt_const
    have j : DifferentiableAt ℂ (fun z : S.model => (z,(0 : Y.model))) x :=
      differentiableAt_id.prodMk c
    have evaluated := e.comp x j
    have tested := l.toContinuousLinearMap.differentiableAt.comp x evaluated
    exact tested
  · intro h q t hq f hf
    classical
    let b := Module.finBasis ℂ (HField Y)
    let term (i : Fin (Module.finrank ℂ (HField Y))) (z : S.model × Y.model) :=
      b.coord i (a z.1) • observe Y f (q z.2) (b i)
    have hs (I : Finset (Fin (Module.finrank ℂ (HField Y)))) :
        DifferentiableAt ℂ (fun z => ∑ i ∈ I, term i z) (x,t) := by
      induction I using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        apply differentiableAt_const
      | @insert i I hi ih =>
        let scalar : S.model → ℂ := fun z => b.coord i (a z)
        have ds : DifferentiableAt ℂ scalar x := h (b.coord i)
        have dfst : DifferentiableAt ℂ (fun z : S.model × Y.model => z.1) (x,t) :=
          (ContinuousLinearMap.fst ℂ S.model Y.model).differentiableAt
        have u := ds.comp (x,t) dfst
        let field : Y.model → Y.model := fun z => observe Y f (q z) (b i)
        have dy : DifferentiableAt ℂ field t := (b i).property q t hq f hf
        have dsnd : DifferentiableAt ℂ (fun z : S.model × Y.model => z.2) (x,t) :=
          (ContinuousLinearMap.snd ℂ S.model Y.model).differentiableAt
        have v := dy.comp (x,t) dsnd
        simp only [Finset.sum_insert hi]
        exact (u.smul v).add ih
    have e : (fun z : S.model × Y.model => ∑ i, term i z) =
        (fun z : S.model × Y.model => observe Y f (q z.2) (a z.1)) := by
      funext z
      exact (expand_observation f (q z.2) (a z.1)).symm
    have d' := hs Finset.univ
    rw [e] at d'
    exact d'

section DirectImage

variable [MulAction G.carrier Y.carrier]

/-- Holomorphic vertical vector fields above U in the associated
    product charts, including the vertical differential on overlaps. -/
def DirectImageHol (P : PrincipalGeometry R S G) (Y : ComplexManifold.{u})
    [MulAction G.carrier Y.carrier] (U : Set S.carrier)
    (w : S.carrier → S.carrier → Y.carrier → Y.model) : Prop :=
  (∀ k s, s ∈ U → s ∈ (baseCover P).U k →
    ∀ (p : S.model → S.carrier) x, p x = s → Plot S p x →
      JointHol S Y (fun z => w k (p z)) x) ∧
  ∀ k l s, s ∈ U → s ∈ (baseCover P).U k → s ∈ (baseCover P).U l →
    ∀ y, w l s (transG P k l s • y) =
      td (modelI Y) (modelI Y) (fun z : Y.carrier => transG P k l s • z) y (w k s y)

def FieldSectionHol (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (U : Set S.carrier) (a : S.carrier → S.carrier → HField Y) : Prop :=
  (∀ k s, s ∈ U → s ∈ (baseCover P).U k →
    ∀ (p : S.model → S.carrier) x, p x = s → Plot S p x →
      ∀ L : HField Y →ₗ[ℂ] ℂ, DifferentiableAt ℂ (fun z => L (a k (p z))) x) ∧
  ∀ k l s, s ∈ U → s ∈ (baseCover P).U k → s ∈ (baseCover P).U l →
    a l s = (fieldCoeff h).move (transG P k l s) (a k s)

/-- Evaluation identifies the direct image with the associated bundle
    of holomorphic fields. The formula applies on every open U. -/
theorem directImage_iff (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (U : Set S.carrier) (hU : IsOpen U)
    (w : S.carrier → S.carrier → Y.carrier → Y.model) :
    DirectImageHol P Y U w ↔ ∃ a, FieldSectionHol P h U a ∧
      ∀ k s, s ∈ U → s ∈ (baseCover P).U k → (a k s).val = w k s := by
  classical
  constructor
  · intro hw
    have hf (k s : S.carrier) (hs : s ∈ U) (hk : s ∈ (baseCover P).U k) :
        w k s ∈ holoFields Y := by
      have hp : Plot S (fun _ => s) (0 : S.model) :=
        Eventually.of_forall fun _ => mdifferentiableAt_const
      exact joint_fiber (S := S) (Y := Y) (a := fun _ => w k s) (x := 0)
        (hw.1 k s hs hk (fun _ => s) 0 rfl hp)
    let a : S.carrier → S.carrier → HField Y := fun k s =>
      if e : w k s ∈ holoFields Y then ⟨w k s,e⟩ else 0
    have e (k s : S.carrier) (hs : s ∈ U) (hk : s ∈ (baseCover P).U k) :
        (a k s).val = w k s := by
      simp only [a,dif_pos (hf k s hs hk)]
    refine ⟨a,⟨?_,?_⟩,e⟩
    · intro k s hs hk p x ex hp
      refine (jointHol_iff (S := S) d (fun z => a k (p z)) x).mp ?_
      refine joint_congr ?_ (hw.1 k s hs hk p x ex hp)
      have hn : ∀ᶠ t in 𝓝 (p x), t ∈ U ∩ (baseCover P).U k := by
        rw [ex]
        exact (hU.inter ((baseCover P).op k)).mem_nhds ⟨hs,hk⟩
      filter_upwards [hp.self_of_nhds.continuousAt.tendsto.eventually hn] with z hz
      exact e k (p z) hz.1 hz.2
    · intro k l s hs hk hl
      apply (field_move_iff h _ _ _).mpr
      intro y
      rw [e k s hs hk,e l s hs hl]
      exact hw.2 k l s hs hk hl y
  · rintro ⟨a,ha,e⟩
    constructor
    · intro k s hs hk p x ex hp
      have h' := (jointHol_iff (S := S) d (fun z => a k (p z)) x).mpr
        (ha.1 k s hs hk p x ex hp)
      refine joint_congr ?_ h'
      have hn : ∀ᶠ t in 𝓝 (p x), t ∈ U ∩ (baseCover P).U k := by
        rw [ex]
        exact (hU.inter ((baseCover P).op k)).mem_nhds ⟨hs,hk⟩
      filter_upwards [hp.self_of_nhds.continuousAt.tendsto.eventually hn] with z hz
      exact (e k (p z) hz.1 hz.2).symm
    · intro k l s hs hk hl y
      have q := (field_move_iff h _ _ _).mp (ha.2 k l s hs hk hl) y
      rw [e k s hs hk,e l s hs hl] at q
      exact q

/-- The infinitesimal action sends holomorphic adjoint sections to
    holomorphic vertical fields. -/
theorem tau_section (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (U : Set S.carrier) (hU : IsOpen U)
    (a : S.carrier → S.carrier → G.model)
    (ha : ∀ k s, s ∈ U → s ∈ (baseCover P).U k →
      ∀ (p : S.model → S.carrier) x, p x = s → Plot S p x →
        ∀ L : G.model →ₗ[ℂ] ℂ, DifferentiableAt ℂ (fun z => L (a k (p z))) x)
    (he : ∀ k l s, s ∈ U → s ∈ (baseCover P).U k → s ∈ (baseCover P).U l →
      a l s = (adCoeff P).move (transG P k l s) (a k s)) :
    DirectImageHol P Y U (fun k s => (tauMap h (a k s)).val) := by
  apply (directImage_iff P h d U hU _).mpr
  refine ⟨fun k s => tauMap h (a k s),⟨?_,?_⟩,fun _ _ _ _ => rfl⟩
  · intro k s hs hk p x ex hp L
    exact ha k s hs hk p x ex hp (L.comp (tauMap h))
  · intro k l s hs hk hl
    change tauMap h (a l s) =
      (fieldCoeff h).move (transG P k l s) (tauMap h (a k s))
    rw [he k l s hs hk hl]
    exact tau_compatible P h _ _

end DirectImage

/-- One-form coefficients indexed by principal frame and base point. -/
abbrev Raw (S : ComplexManifold.{u}) (V : Type u) [AddCommGroup V] [Module ℂ V] :=
  S.carrier → S.carrier → S.model →ₗ[ℂ] V

def post (T : V →ₗ[ℂ] W) (a : Raw S V) : Raw S W :=
  fun k s => T.comp (a k s)

theorem post_sub (T : V →ₗ[ℂ] W) (a b : Raw S V) :
    post T (a - b) = post T a - post T b := by
  funext k s
  apply LinearMap.ext
  intro v
  exact map_sub T (a k s v) (b k s v)

theorem post_neg (T : V →ₗ[ℂ] W) (a : Raw S V) :
    post (-T) a = -post T a := by
  funext k s
  apply LinearMap.ext
  intro v
  rfl

/-- Vertical velocity of the local flat splitting in frame i, expressed
    in frame k by the right logarithmic differential. -/
def flatLift (P : PrincipalGeometry R S G) (i : S.carrier) : Raw S G.model :=
  fun k s => (logarithmic S G (transG P i k) s).toLinearMap

theorem flatLift_velocity (P : PrincipalGeometry R S G) (i k s : S.carrier)
    (hi : s ∈ (baseCover P).U i) (hk : s ∈ (baseCover P).U k) (v : S.model) :
    flatLift P i k s v = td (modelI S) (modelI G)
      (fun t => (P.chart k ((P.right (transG P i k s)⁻¹).toFun (frameAt P i t))).2) s v := by
  change td (modelI S) (modelI G)
    (fun t => transG P i k t * (transG P i k s)⁻¹) s v = _
  apply differential_germ (M := S) (N := G) (v := v)
  filter_upwards [((baseCover P).op i).mem_nhds hi,
    ((baseCover P).op k).mem_nhds hk] with t ht hu
  have hx := chart_source P k (frameAt P i t)
    (by rw [frame_over P i t ht]; exact hu)
  exact (P.right_label k (frameAt P i t) hx (transG P i k s)⁻¹).symm

theorem flat_change (P : PrincipalGeometry R S G) (i k l s : S.carrier)
    (hi : s ∈ (baseCover P).U i) (hk : s ∈ (baseCover P).U k)
    (hl : s ∈ (baseCover P).U l) (v : S.model) :
    flatLift P i l s v = flatLift P k l s v +
      (adCoeff P).move (transG P k l s) (flatLift P i k s v) := by
  let g : S.carrier → G.carrier := fun t => transG P k l t * transG P i k t
  have h : transG P i l =ᶠ[𝓝 s] g := by
    filter_upwards [((baseCover P).op i).mem_nhds hi,((baseCover P).op k).mem_nhds hk,
      ((baseCover P).op l).mem_nhds hl] with t ht hu hv
    exact transG_cocycle P i k l t ht hu hv
  have hs : transG P i l s = g s := transG_cocycle P i k l s hi hk hl
  have e : (fun t => transG P i l t * (transG P i l s)⁻¹) =ᶠ[𝓝 s]
      (fun t => g t * (g s)⁻¹) := by
    filter_upwards [h] with t ht
    rw [ht,hs]
  exact (differential_germ (M := S) (N := G) e v).trans
    (logarithmic_product P (transG_hol P k l s hk hl) (transG_hol P i k s hi hk) v)

variable {P : PrincipalGeometry R S G} {A : Coefficients G V} {B : Coefficients G W}

def pulled (a : Raw S V) (k : S.carrier) (p : S.model → S.carrier)
    (v : S.model) (z : S.model) : V :=
  a k (p z) (td 𝓘(ℂ,S.model) (modelI S) p z v)

def sample (a : Raw S V) (k : S.carrier) (p : S.model → S.carrier)
    (v : S.model) (L : V →ₗ[ℂ] ℂ) : S.model → ℂ :=
  fun z => L (pulled a k p v z)

theorem sample_sub (a b : Raw S V) (k : S.carrier) (p : S.model → S.carrier)
    (v : S.model) (L : V →ₗ[ℂ] ℂ) :
    sample (a - b) k p v L = sample a k p v L - sample b k p v L := by
  funext z
  exact map_sub L (pulled a k p v z) (pulled b k p v z)

def TensorAt (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (a : Raw S V) (s : S.carrier) : Prop :=
  ∀ k l, s ∈ (baseCover P).U k → s ∈ (baseCover P).U l → ∀ v,
    a l s v = A.move (transG P k l s) (a k s v)

def RawHol (P : PrincipalGeometry R S G) (a : Raw S V) (s : S.carrier) : Prop :=
  ∀ k, s ∈ (baseCover P).U k → ∀ (p : S.model → S.carrier) (x : S.model),
    p x = s → Plot S p x → ∀ v L, DifferentiableAt ℂ (sample a k p v L) x

theorem fieldRawHol_iff (P : PrincipalGeometry R S G)
    (d : FiniteDimensional ℂ (HField Y)) (a : Raw S (HField Y)) (s : S.carrier) :
    RawHol P a s ↔ ∀ k, s ∈ (baseCover P).U k →
      ∀ (p : S.model → S.carrier) x, p x = s → Plot S p x → ∀ v,
        JointHol S Y (fun z => (pulled a k p v z).val) x := by
  constructor
  · intro h k hk p x e hp v
    exact (jointHol_iff (S := S) d (pulled a k p v) x).mpr (h k hk p x e hp v)
  · intro h k hk p x e hp v
    exact (jointHol_iff (S := S) d (pulled a k p v) x).mp (h k hk p x e hp v)

theorem rawHol_sub {a b : Raw S V} {s : S.carrier}
    (ha : RawHol P a s) (hb : RawHol P b s) : RawHol P (a - b) s := by
  intro k hk p x e hp v L
  rw [sample_sub]
  exact (ha k hk p x e hp v L).sub (hb k hk p x e hp v L)

theorem rawHol_post (T : V →ₗ[ℂ] W) {a : Raw S V} {s : S.carrier}
    (ha : RawHol P a s) : RawHol P (post T a) s := by
  intro k hk p x e hp v L
  exact ha k hk p x e hp v (L.comp T)

theorem tensor_post {T : V →ₗ[ℂ] W} (h : Intertwines A B T)
    {a : Raw S V} {s : S.carrier} (ha : TensorAt P A a s) :
    TensorAt P B (post T a) s := by
  intro k l hk hl v
  change T (a l s v) = B.move (transG P k l s) (T (a k s v))
  rw [ha k l hk hl v,h _ _]

theorem flat_hol (P : PrincipalGeometry R S G) (i s : S.carrier)
    (hi : s ∈ (baseCover P).U i) : RawHol P (flatLift P i) s := by
  intro k hk p x e hp v L
  have h : ∀ᶠ t in 𝓝 (p x), MDifferentiableAt (modelI S) (modelI G) (transG P i k) t := by
    rw [e]
    filter_upwards [((baseCover P).op i).mem_nhds hi,((baseCover P).op k).mem_nhds hk]
      with t ht hu
    exact transG_hol P i k t ht hu
  exact logarithmic_hol P (transG P i k) p x hp h v L

end NzLean.ComplexGeometry.Theorem237
end
