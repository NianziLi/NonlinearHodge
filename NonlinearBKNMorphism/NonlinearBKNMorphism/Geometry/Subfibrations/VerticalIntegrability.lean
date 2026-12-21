import NonlinearBKNMorphism.Geometry.Correspondence.HolomorphicSubmersion
import NonlinearBKNMorphism.Geometry.Linearization.SmoothSplittings
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianDifferential

/-!
# A criterion for relative complex structures

Jointly smooth fiber coordinates with injective vertical differential
suffice. Adjoining the base chart gives a local diffeomorphism. Use it
to compute both the endomorphism on smooth tangent germs and the bracket
on arbitrary smooth scalar test functions. Only vertical derivatives
are required to obey the Cauchy–Riemann equation.
-/

open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open NonlinearBKNMorphism.Linearization.Curved
open scoped Manifold Topology ContDiff
open Complex Filter VectorField
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Vertical
universe u v w
variable {B V : Type u} {X : Type v} {S : Type w}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace (B × V) X]
  [TopologicalSpace S] [ChartedSpace B S]

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IS" => 𝓘(ℝ,B)
variable {f : X → S} {J : VerticalEnd B V f}

theorem paired {B D V : Type u} {N : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace N] [ChartedSpace D N] {x : N} {g : N → B} {h : N → V}
    (hg : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ g x)
    (hh : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ h x) (v : D) :
    realD D (B × V) (fun y => (g y,h y)) x v = (realD D B g x v,realD D V h x v) := by
  let k := fun y => (g y,h y)
  have dk := (hg.prodMk_space hh).mdifferentiableAt (by simp)
  have dp {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] (p : (B × V) →L[ℝ] A) :
      p (realD D (B × V) k x v) = realD D A (p ∘ k) x v := by
    rw [realD_comp x (p.differentiableAt.mdifferentiableAt) dk,realD_model,
      p.hasFDerivAt.fderiv]
    rfl
  exact Prod.ext (dp (ContinuousLinearMap.fst ℝ B V)) (dp (ContinuousLinearMap.snd ℝ B V))

/-- A smooth system of holomorphic coordinates on each nearby fiber. -/
def Probes (J : VerticalEnd B V f) : Prop :=
  ∀ x : X, ∃ φ : X → V,
    Function.Injective (fun v : verticalSpace B V f x => realD E V φ x v.val) ∧
      ∀ᶠ y in 𝓝 x, ContMDiffAt IX 𝓘(ℝ,V) ∞ φ y ∧
        ∀ a : verticalSpace B V f y, realD E V φ y (J y a).val = I • realD E V φ y a.val

structure Frame (J : VerticalEnd B V f) (x : X) where
  e : OpenPartialHomeomorph X E
  mem : x ∈ e.source
  inv : ContMDiffAt IX IX ∞ e.symm (e x)
  regular : ∀ᶠ y in 𝓝 x, ContMDiffAt IX IX ∞ e y ∧
    (∀ v : E, (realD E E e y v).1 = 0 ↔ realD E B f y v = 0) ∧
    (∀ a : verticalSpace B V f y, realD E E e y (J y a).val = I • realD E E e y a.val)

variable [IsManifold 𝓘(ℝ,B × V) ∞ X]

/-- Use the inverse function theorem to adjoin the base variables. -/
theorem Probes.frame [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,B) ∞ S]
    (h : Probes J) (hs : ContMDiff IX IS ∞ f) (x : X) : Nonempty (Frame J x) := by
  obtain ⟨φ,hφ,hreg⟩ := h x
  let d := chartAt B (f x)
  let g : X → E := fun y => (d (f y),φ y)
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have aux : ∀ᶠ y in 𝓝 x, ContMDiffAt IX IX ∞ g y ∧
      (∀ v : E, (realD E E g y v).1 = 0 ↔ realD E B f y v = 0) ∧
      (∀ v : E, (realD E E g y v).2 = realD E V φ y v) ∧
      (∀ a : verticalSpace B V f y, realD E E g y (J y a).val = I • realD E E g y a.val) := by
    filter_upwards [hreg,(hs x).continuousAt.eventually
      (d.open_source.eventually_mem (mem_chart_source _ _))] with y hy hd
    have hd₁ : ContMDiffAt IS IS ∞ d (f y) :=
      contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hd)
    have hd₂ : ContMDiffAt IS IS ∞ d.symm (d (f y)) :=
      contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds (d.map_source hd))
    have hi := (realD_left_inv d hd (hd₁.mdifferentiableAt hne) (hd₂.mdifferentiableAt hne)).injective
    have hf := hd₁.comp y (hs y)
    have pair (v : E) : realD E E g y v =
        (realD B B d (f y) (realD E B f y v),realD E V φ y v) := by
      have h := paired hf hy.1 v
      rw [realD_comp y (hd₁.mdifferentiableAt hne) ((hs y).mdifferentiableAt hne)] at h
      exact h
    have first (v : E) : (realD E E g y v).1 = 0 ↔ realD E B f y v = 0 := by
      rw [pair]
      exact ⟨fun e => hi (e.trans (map_zero _).symm), fun e => by simp [e]⟩
    refine ⟨hf.prodMk_space hy.1,first,fun v => congrArg Prod.snd (pair v),?_⟩
    intro a
    apply Prod.ext
    · change _ = I • (realD E E g y a.val).1
      rw [(first _).mpr (J y a).property,(first _).mpr a.property,smul_zero]
    · erw [pair,pair]
      exact hy.2 a
  obtain ⟨hg,hfst,hsnd,_⟩ := aux.self_of_nhds
  have hin : Function.Injective (realD E E g x) := by
    change Function.Injective (realD E E g x).toLinearMap
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change realD E E g x v = 0 at hv
    let z : verticalSpace B V f x := ⟨v,(hfst v).mp (congrArg Prod.fst hv)⟩
    have hz : z = 0 := hφ (by
      change realD E V φ x v = realD E V φ x 0
      rw [← hsnd,hv,map_zero]
      rfl)
    exact congrArg Subtype.val hz
  have hi : Function.Bijective (realD E E g x) :=
    ⟨hin,(LinearMap.injective_iff_surjective (f := (realD E E g x).toLinearMap)).mp hin⟩
  let _ := FiniteDimensional.completeSpace ℝ E
  let a := chartAt E x
  let w := g ∘ a.symm
  have ha : x ∈ a.source := mem_chart_source E x
  have hw : ContDiffWithinAt ℝ ∞ w (Set.range (id : E → E)) (a x) :=
    (contMDiffAt_iff.mp hg).2
  rw [Set.range_id, contDiffWithinAt_univ] at hw
  let L := (LinearEquiv.ofBijective (realD E E g x).toLinearMap hi).toContinuousLinearEquiv
  have he : fderiv ℝ w (a x) = L.toContinuousLinearMap := by
    change _ = realD E E g x
    unfold realD mfderiv
    rw [ite_eq_left (hg.mdifferentiableAt hne)]
    change _ = fderivWithin ℝ w (Set.range (id : E → E)) (a x)
    rw [Set.range_id, fderivWithin_univ]
  have hd : HasFDerivAt w L.toContinuousLinearMap (a x) :=
    he ▸ (hw.differentiableAt hne).hasFDerivAt
  let b := hw.toOpenPartialHomeomorph w hd hne
  let e := a.trans b
  have hx : x ∈ e.source := ⟨ha, hw.mem_toOpenPartialHomeomorph_source hd hne⟩
  have eq (y : X) (hy : y ∈ a.source) : e y = g y := congrArg g (a.left_inv hy)
  have hb : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ b.symm (e x) :=
    contMDiffAt_iff_contDiffAt.mpr (hw.to_localInverse hd hne)
  have ha' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ a.symm (b.symm (e x)) :=
    (contMDiffOn_chart_symm (x := x)).contMDiffAt
      (a.open_target.mem_nhds (e.map_source hx).2)
  have hi' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm (e x) := ha'.comp (e x) hb
  have ee : (e : X → E) =ᶠ[𝓝 x] g :=
    (a.open_source.eventually_mem ha).mono eq
  refine ⟨⟨e,hx,hi',?_⟩⟩
  filter_upwards [aux,ee.eventuallyEq_nhds] with y hy hy'
  refine ⟨hy.1.congr_of_eventuallyEq hy', ?_⟩
  rw [realD_congr hy']
  exact ⟨hy.2.1,hy.2.2.2⟩

theorem smooth [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] (h : ∀ x, Nonempty (Frame J x)) : SmoothVerticalEnd B V f J := by
  intro a x ha
  obtain ⟨c⟩ := h x
  let e := c.e
  let l := (chartAt E x) ∘ e.symm
  have he := c.regular.self_of_nhds.1
  have hc : ContMDiffAt IX IX ∞ (chartAt E x) x := contMDiffAt_extChartAt
  have hl : ContDiffAt ℝ ∞ l (e x) :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp_of_eq c.inv (e.left_inv c.mem))
  have dl : ContMDiffAt IX 𝓘(ℝ,E →L[ℝ] E) ∞ (fderiv ℝ l) (e x) :=
    contMDiffAt_iff_contDiffAt.mpr (hl.fderiv_right (m := ∞) (by simp))
  let r : (E) →L[ℝ] (E) := I • ContinuousLinearMap.id ℝ (E)
  have dr := r.contDiff.contMDiff.contMDiffAt.comp x (tangent_eval he ha)
  apply ((dl.comp x he).clm_apply dr).congr_of_eventuallyEq
  have eq : (chartAt E x : X → E) =ᶠ[𝓝 x] l ∘ e := by
    filter_upwards [e.open_source.eventually_mem c.mem] with y hy
    exact (congrArg (chartAt E x) (e.left_inv hy)).symm
  filter_upwards [eq.eventuallyEq_nhds,c.regular,he.continuousAt.eventually
      ((hl.of_le (m := 1) (by simp)).eventually (by decide))] with y hy dy dl'
  have d := realD_congr (D := E) (A := E) hy
  rw [realD_comp y (dl'.differentiableAt one_ne_zero).mdifferentiableAt
    (dy.1.mdifferentiableAt (by simp)), realD_model] at d
  change realD E E (chartAt E x) y (J y (a y)).val =
    fderiv ℝ l (e y) (I • realD E E e y (a y).val)
  rw [d]
  exact congrArg (fderiv ℝ l (e y)) (dy.2.2 (a y))

open NonlinearBKNMorphism.Graphs.Suspension.HolomorphicSubmersion
open private rot rot_diff bracket act act_diff vertical_pair model_action from
  NonlinearBKNMorphism.Geometry.Correspondence.HolomorphicSubmersion

variable {sq : ∀ y : X, ∀ a : verticalSpace B V f y, J y (J y a) = -a}
  {x : X}

private def coords (c : Frame J x)
    (a : (y : X) → eigen10 B V f J sq y) (t : E) : E :=
  let y := c.e.symm t
  realD E E c.e y (vr (a y).val)

private theorem coords_smooth (c : Frame J x)
    {a : (y : X) → eigen10 B V f J sq y}
    (ha : SmoothComplexAt B V (fun y => (a y).val) x) :
    DifferentiableAt ℝ (coords c a) (c.e x) :=
  ((tangent_eval c.regular.self_of_nhds.1 ha.1).comp_of_eq c.inv
    (c.e.left_inv c.mem)).contDiffAt.differentiableAt (by simp)

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
private theorem pull_smooth (c : Frame J x)
    {g : X → ℂ} (hg : ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ g x) :
    ContDiffAt ℝ ∞ (g ∘ c.e.symm) (c.e x) :=
  (hg.comp_of_eq c.inv (c.e.left_inv c.mem)).contDiffAt

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
private theorem scalar_eq (c : Frame J x) {y : X} (hy : y ∈ c.e.source)
    (de : ContMDiffAt IX IX ∞ c.e y) {g : X → ℂ}
    (hg : DifferentiableAt ℝ (g ∘ c.e.symm) (c.e y)) (v : E) :
    scalarD B V g y v =
      fderiv ℝ (g ∘ c.e.symm) (c.e y) (realD E E c.e y v) := by
  have he : g =ᶠ[𝓝 y] (g ∘ c.e.symm) ∘ c.e := by
    filter_upwards [c.e.open_source.mem_nhds hy] with z hz
    simp only [Function.comp_apply,c.e.left_inv hz]
  have h := realD_congr (D := E) (A := ℂ) he
  rw [realD_comp y hg.mdifferentiableAt (de.mdifferentiableAt (by simp)),realD_model] at h
  exact DFunLike.congr_fun h v

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
private theorem act_eq (c : Frame J x) {y : X} (hy : y ∈ c.e.source)
    (de : ContMDiffAt IX IX ∞ c.e y)
    (cr : ∀ a : verticalSpace B V f y,
      realD E E c.e y (J y a).val = I • realD E E c.e y a.val)
    {g : X → ℂ} (hg : DifferentiableAt ℝ (g ∘ c.e.symm) (c.e y))
    (a : verticalSpace B V f y) (w : E) (hw : realD E E c.e y a.val = w) :
    tangentAction B V y (vec a.val ((-J y) a).val) g =
      (2 : ℂ)⁻¹ • (fderiv ℝ (g ∘ c.e.symm) (c.e y) w -
        I • fderiv ℝ (g ∘ c.e.symm) (c.e y) (I • w)) := by
  let u : E := a.val
  let v : E := (J y a).val
  have du : realD E E c.e y u = w := hw
  have dv : realD E E c.e y v = I • w := (cr a).trans (by rw [hw])
  change (scalarD B V g y u + I * scalarD B V g y (-v)) / 2 = _
  rw [scalar_eq c hy de hg,scalar_eq c hy de hg,du,map_neg,dv,map_neg,
    smul_eq_mul,smul_eq_mul]
  ring

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
private theorem action_one (c : Frame J x) {y : X} (hy : y ∈ c.e.source)
    (de : ContMDiffAt IX IX ∞ c.e y)
    (cr : ∀ a : verticalSpace B V f y,
      realD E E c.e y (J y a).val = I • realD E E c.e y a.val)
    (a : (t : X) → eigen10 B V f J sq t) {g : X → ℂ}
    (hg : DifferentiableAt ℝ (g ∘ c.e.symm) (c.e y)) :
    fieldAction B V (fun t => (a t).val) g y =
      act (coords c a) (g ∘ c.e.symm) (c.e y) := by
  have hw : coords c a (c.e y) = realD E E c.e y (vr (a y).val) := by
    unfold coords
    rw [c.e.left_inv hy]
  change tangentAction B V y (a y).val g =
      (2 : ℂ)⁻¹ • (fderiv ℝ (g ∘ c.e.symm) (c.e y) (coords c a (c.e y)) -
        I • fderiv ℝ (g ∘ c.e.symm) (c.e y) (I • coords c a (c.e y)))
  rw [hw]
  rcases a y with ⟨_,v,rfl⟩
  exact act_eq c hy de cr hg v _ rfl

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
private theorem inv_tendsto (c : Frame J x) :
    Tendsto c.e.symm (𝓝 (c.e x)) (𝓝 x) := by
  simpa only [c.e.left_inv c.mem] using c.inv.continuousAt.tendsto

private theorem action_two [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] (c : Frame J x)
    (a b : (t : X) → eigen10 B V f J sq t)
    (hb : SmoothComplexAt B V (fun y => (b y).val) x)
    {g : X → ℂ} (hg : ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ g x) :
    fieldAction B V (fun y => (a y).val) (fieldAction B V (fun y => (b y).val) g) x =
      act (coords c a) (act (coords c b) (g ∘ c.e.symm)) (c.e x) := by
  let e := c.e
  have hd := pull_smooth c hg
  have he : fieldAction B V (fun y => (b y).val) g ∘ e.symm =ᶠ[𝓝 (e x)]
      act (coords c b) (g ∘ e.symm) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source c.mem),
      (hd.of_le (m := 1) (by simp)).eventually (by decide),
      (inv_tendsto c).eventually c.regular] with t ht h hr
    have hm : DifferentiableAt ℝ (g ∘ c.e.symm) (c.e (c.e.symm t)) := by
      rw [c.e.right_inv ht]
      exact h.differentiableAt (by decide)
    have h' := action_one c (e.map_target ht) hr.1 hr.2.2 b hm
    rw [c.e.right_inv ht] at h'
    exact h'
  have hr := c.regular.self_of_nhds
  rw [action_one c c.mem hr.1 hr.2.2 a
    (he.differentiableAt_iff.mpr (act_diff (coords_smooth c hb) hd).1)]
  unfold act
  rw [he.fderiv_eq]
  rfl

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
private theorem fst_zero (c : Frame J x) (a : (t : X) → eigen10 B V f J sq t) :
    ∀ᶠ t in 𝓝 (c.e x), (coords c a t).1 = 0 := by
  filter_upwards [(inv_tendsto c).eventually c.regular] with t ht
  apply (ht.2.1 _).mpr
  rcases a (c.e.symm t) with ⟨_,v,rfl⟩
  exact v.property

omit [NormedSpace ℂ B] [NormedSpace ℂ V] in
private theorem fst_lie {A D : E → E} {t : E}
    (ha : DifferentiableAt ℝ A t) (hd : DifferentiableAt ℝ D t)
    (va : ∀ᶠ z in 𝓝 t, (A z).1 = 0) (vd : ∀ᶠ z in 𝓝 t, (D z).1 = 0) :
    (lieBracket ℝ A D t).1 = 0 := by
  let p := ContinuousLinearMap.fst ℝ B V
  have dp (z : E) : fderiv ℝ p z = p := p.hasFDerivAt.fderiv
  change p (lieBracket ℝ A D t) = 0
  rw [← dp t]
  apply vertical_pair ha hd p.contDiff.contDiffAt
  · filter_upwards [va] with z hz
    rw [dp]
    exact hz
  · filter_upwards [vd] with z hz
    rw [dp]
    exact hz

/-- The relative (1,0) distribution is closed under brackets of smooth germs. -/
theorem integrable [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] (sq : ∀ y : X, ∀ a : verticalSpace B V f y, J y (J y a) = -a)
    (h : ∀ x, Nonempty (Frame J x)) : BracketClosed B V (eigen10 B V f J sq) := by
  intro a b x ha hb
  obtain ⟨c⟩ := h x
  let w := bracket (coords c a) (coords c b) (c.e x)
  have hr := c.regular.self_of_nhds
  have ha' := coords_smooth c ha
  have hb' := coords_smooth c hb
  have hrot (a : (t : X) → eigen10 B V f J sq t) :
      ∀ᶠ t in 𝓝 (c.e x), (rot (coords c a) t).1 = 0 := by
    filter_upwards [fst_zero c a] with t ht
    change I • (coords c a t).1 = 0
    rw [ht,smul_zero]
  have hw : w.1 = 0 := by
    simp only [w,bracket,Prod.smul_fst,Prod.fst_sub,
      fst_lie ha' hb' (fst_zero c a) (fst_zero c b),
      fst_lie (rot_diff ha') (rot_diff hb') (hrot a) (hrot b),sub_self,smul_zero]
  let u := realD E E c.e.symm (c.e x) w
  have hu : realD E E c.e x u = w := by
    have h := realD_left_inv c.e.symm (c.e.map_source c.mem)
      (c.inv.mdifferentiableAt (by simp))
      (by rw [c.e.left_inv c.mem]; exact hr.1.mdifferentiableAt (by simp)) w
    rw [c.e.left_inv c.mem] at h
    exact h
  let v : verticalSpace B V f x := ⟨u,(hr.2.1 u).mp (by rw [hu,hw])⟩
  refine ⟨⟨vec v.val ((-J x) v).val,v,rfl⟩,?_⟩
  intro g hg
  rw [action_two c a b hb hg,action_two c b a ha hg,
    ← model_action ha' hb' (pull_smooth c hg)]
  exact act_eq c c.mem hr.1 hr.2.2 ((pull_smooth c hg).differentiableAt (by simp)) v w hu

end NonlinearBKNMorphism.Subfibrations.Vertical
