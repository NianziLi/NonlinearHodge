import NonlinearBKNMorphism.Geometry.Correspondence.AtlasDomain
import NonlinearBKNMorphism.Geometry.Linearization.AdaptedProduct

/-!
# Saturated relative coordinates

Use the vertical Cauchy–Riemann equation alone. The base coordinates can
be changed independently and the fiber coordinates admit complex affine
changes of scale. Two auxiliary charts and a countable collection of boxes
give a common open domain over a saturated neighborhood, even when the
fibers are noncompact.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global Filter Set ComplexCoordinates
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

universe u v w z j

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local instance relativeBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance relativeRealBase : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local notation "E" => B × V
local notation "IR" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

open Suspension.PathCover


namespace RelativeAtlas

open Linearization.Curved

variable (H : RealConnection B V P.f)
  (hA : ∀ y : X, ∃ c : Adapted (B := B) (V := V) P.f P.J, y ∈ c.total.source)
set_option maxHeartbeats 1000000
local notation "k" => chartAt B

/-- Relative holomorphicity of a parametrization at one point. -/
def Vertical (H : RealConnection B V P.f) (p : E → X) (t : E) : Prop :=
  ∀ a : V, D E E p t (0, Complex.I • a) = (inducedJ P H).J (p t) (D E E p t (0,a))

def Compatible (H : RealConnection B V P.f) (s : S) (p : OpenPartialHomeomorph E X)
    (L : Set E) : Prop :=
  ∀ t ∈ L, P.f (p t) ∈ (k s).source ∧ k s (P.f (p t)) = k s s + t.1 ∧
    Vertical (P := P) H p t

/-- Record the real regularity of both directions of the base chart. -/
private def product (c : Adapted (B := B) (V := V) P.f P.J) : ProductChart P V where
  d := c.base
  c := c.total
  base := c.base_holomorphic.of_le (by simp)
  invBase := c.base_inverse.of_le (by simp)
  real := by
    intro x hx
    have a := c.base_holomorphic.contMDiffAt (c.base.open_source.mem_nhds hx)
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_iff_source, modelWithCornersSelf_coe, Set.range_id,
      contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt] at a ⊢
    exact a.restrict_scalars ℝ
  invReal := by
    intro x hx
    have a := c.base_inverse.contMDiffAt (c.base.open_target.mem_nhds hx)
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_iff_target,contMDiffAt_iff_contDiffAt] at a ⊢
    exact ⟨a.1,a.2.restrict_scalars ℝ⟩
  chart := c.total_smooth
  inv := c.total_inverse
  «over» x hx := ⟨c.lies_over x hx,c.projection x hx⟩
  cr := c.fiber_holomorphic

private theorem inverse_vertical (c : ProductChart P V) {t : E} (ht : t ∈ c.c.target) :
    Vertical (P := P) H c.c.symm t := by
  intro a
  let w (b : V) : verticalSpace B V P.f (c.c.symm t) := ⟨c.back t b, c.back_vertical ht b⟩
  have e : w (Complex.I • a) = P.J (c.c.symm t) (w a) := by
    apply c.fiber_injective (c.c.map_target ht)
    rw [c.cr _ (c.c.map_target ht) (w a)]
    exact (c.back_fiber ht _).trans (congrArg (Complex.I • ·) (c.back_fiber ht a).symm)
  exact (congrArg Subtype.val e).trans ((inducedJ P H).vertical _ (w a)).symm

/-- The vertical restriction of the parameter change is complex affine.
Its base component may vary with the base variable. -/
private theorem vertical_comp {p : E → X} {e : E → E} {t : E}
    (hp : MDifferentiableAt IR IR p (e t)) (he : MDifferentiableAt IR IR e t)
    (hv : Vertical (P := P) H p (e t)) (b : B) (z : V) (r : ℂ)
    (h : ∀ w : V, e (t.1,w) = (b,z + r • w)) :
    Vertical (P := P) H (p ∘ e) t := by
  have hder (a : V) : realD E E e t (0,a) = (0,r • a) := by
    let i (w : V) := (t.1,w)
    have hi := (hasFDerivAt_const (𝕜 := ℝ) t.1 t.2).prodMk (hasFDerivAt_id t.2)
    have de := (mdifferentiableAt_iff_differentiableAt.mp he).hasFDerivAt.comp t.2
      (f := i) hi
    have eq : e ∘ i = fun w => (b,z + r • w) := funext h
    rw [eq] at de
    have d := (hasFDerivAt_const (𝕜 := ℝ) b t.2).prodMk
      (((hasFDerivAt_id (𝕜 := ℝ) t.2).const_smul r).const_add z)
    rw [realD_model]
    exact DFunLike.congr_fun (de.unique d) a
  intro a
  change realD E E (p ∘ e) t (0,Complex.I • a) =
    (inducedJ P H).J (p (e t)) (realD E E (p ∘ e) t (0,a))
  rw [realD_comp t hp he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hder,hder,smul_comm r Complex.I]
  exact hv _

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ, B) 1 S]
  [FiniteDimensional ℝ V] [T2Space S] [SecondCountableTopology S] in
private theorem base_change (s d : OpenPartialHomeomorph S B)
    (hs : ContMDiffOn IB IB ∞ s.symm s.target) (hd : ContMDiffOn IB IB ∞ d d.source) :
    let e := (s.symm.trans d).prod (OpenPartialHomeomorph.refl V)
    ContMDiffOn IR IR ∞ e e.source := by
  have h : ContMDiffOn IB IB ∞ (s.symm.trans d) (s.symm.trans d).source :=
    hd.comp (hs.mono fun _ hz => hz.1) (fun _ hz => hz.2)
  exact contMDiffOn_iff_contDiffOn.mpr
    ((contMDiffOn_iff_contDiffOn.mp h).prodMap (contDiff_id.contDiffOn (s := Set.univ)))

include hA in
private theorem point (s : S) (y : X) (hy : P.f y ∈ (k s).source) :
    ∃ (p : OpenPartialHomeomorph E X) (v : V),
      (k s (P.f y),v) ∈ p.source ∧ p (k s (P.f y),v) = y ∧
      ContMDiffOn IR IR ∞ p p.source ∧ ContMDiffOn IR IR ∞ p.symm p.target ∧
      ∀ t ∈ p.source, P.f (p t) ∈ (k s).source ∧ k s (P.f (p t)) = t.1 ∧
        Vertical (P := P) H p t := by
  obtain ⟨a,ha⟩ := hA y
  let c := product (P := P) a
  let e := ((k s).symm.trans c.d).prod (OpenPartialHomeomorph.refl V)
  let p := e.trans c.c.symm
  have hz : y ∈ c.c.source := ha
  let q := (k s (P.f y),(c.c y).2)
  have hq : e q = c.c y := by
    change (c.d ((k s).symm (k s (P.f y))), (c.c y).2) = c.c y
    rw [(k s).left_inv hy]
    exact Prod.ext (c.over y hz).2.symm rfl
  have hd : ContMDiffOn IR IR ∞ e e.source :=
    base_change (k s) c.d contMDiffOn_chart_symm c.real
  have hd' : ContMDiffOn IR IR ∞ e.symm e.target :=
    base_change c.d (k s) c.invReal contMDiffOn_chart
  refine ⟨p,q.2,⟨⟨⟨(k s).map_source hy,?_⟩,mem_univ _⟩,?_⟩,
    (congrArg c.c.symm hq).trans (c.c.left_inv hz),?_,?_,?_⟩
  · change (k s).symm (k s (P.f y)) ∈ c.d.source
    rw [(k s).left_inv hy]
    exact (c.over y hz).1
  · change e q ∈ c.c.target
    rw [hq]
    exact c.c.map_source hz
  · exact c.inv.comp (hd.mono fun _ h => h.1) (fun _ h => h.2)
  · exact hd'.comp (c.chart.mono fun _ h => h.1) (fun _ h => h.2)
  intro t ht
  have ht₁ : t ∈ e.source := ht.1
  have ht₂ : e t ∈ c.c.target := ht.2
  have hl : t.1 ∈ (k s).target := ht₁.1.1
  have hr : (k s).symm t.1 ∈ c.d.source := ht₁.1.2
  have hw : P.f (p t) = (k s).symm t.1 :=
    (c.projection ht₂).trans (c.d.left_inv hr)
  refine ⟨hw.symm ▸ (k s).map_target hl, (congrArg (k s) hw).trans ((k s).right_inv hl),?_⟩
  have h₁ := (hd.contMDiffAt (e.open_source.mem_nhds ht₁)).mdifferentiableAt (by simp)
  have h₂ := (c.invAt ht₂).mdifferentiableAt (by simp)
  apply vertical_comp H h₂ h₁ (inverse_vertical H c ht₂) (e t).1 0 1
  intro w
  rw [one_smul,zero_add]
  rfl

include hA in
/-- A neighborhood of a point admits any prescribed vertical ball after
an affine reparametrization. The base neighborhood is independent of that ball. -/
theorem local_product (s : S) (y : X) (hy : P.f y ∈ (k s).source)
    (O : Set X) (ho : O ∈ 𝓝 y) :
    ∃ W : Set B, W ∈ 𝓝 (k s (P.f y) - k s s) ∧
      ∀ (z : V) (r : ℝ), 0 < r →
      ∃ p : OpenPartialHomeomorph E X,
        p (k s (P.f y) - k s s,z) = y ∧
        W ×ˢ Metric.ball z r ⊆ p.source ∧
        MapsTo p (W ×ˢ Metric.ball z r) O ∧
        ContMDiffOn IR IR ∞ p p.source ∧ ContMDiffOn IR IR ∞ p.symm p.target ∧
        Compatible (P := P) H s p p.source := by
  obtain ⟨q,v,hq,hv,f,g,h⟩ := point H hA s y hy
  let a := k s (P.f y)
  let b := k s s
  have hq' : q.source ∩ q ⁻¹' O ∈ 𝓝 (a,v) := by
    have hd := q.continuousAt hq
    exact inter_mem (q.open_source.mem_nhds hq) (hd.preimage_mem_nhds (hv.symm ▸ ho))
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hq'
  refine ⟨Metric.ball (a-b) δ,Metric.ball_mem_nhds _ hδ,?_⟩
  intro z r hr
  let c : ℂ := ↑(δ/r)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hδ hr).ne'
  let e := Axes.adjust b (v - c • z) c hc
  have he : ContDiff ℂ ∞ e := Axes.forward _ _ _ _
  have he' : ContDiff ℂ ∞ e.symm := Axes.backward _ _ _ _
  have hd : ContMDiff IR IR ∞ e := (he.restrict_scalars ℝ).contMDiff
  have hd' : ContMDiff IR IR ∞ e.symm := (he'.restrict_scalars ℝ).contMDiff
  have heq : e (a-b,z) = (a,v) := by
    change (b+(a-b),v-c • z+c • z) = (a,v)
    rw [add_sub_cancel,sub_add_cancel]
  have hm (t : E) (ht : t ∈ Metric.ball (a-b) δ ×ˢ Metric.ball z r) :
      e t ∈ q.source ∩ q ⁻¹' O := by
    apply hs
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    change dist (b + t.1) a < δ ∧ dist (v - c • z + c • t.2) v < δ
    rw [dist_eq_norm,show b + t.1 - a = t.1 - (a-b) by abel,← dist_eq_norm]
    refine ⟨ht.1,?_⟩
    rw [dist_eq_norm,show v - c • z + c • t.2 - v = c • (t.2 - z) by rw [smul_sub]; abel,
      norm_smul,← dist_eq_norm]
    have ht₂ : dist t.2 z < r := ht.2
    rw [show ‖c‖ = δ/r by simp [c,abs_of_pos hδ,abs_of_pos hr]]
    exact (mul_lt_mul_of_pos_left ht₂ (div_pos hδ hr)).trans_eq (div_mul_cancel₀ _ hr.ne')
  refine ⟨e.toOpenPartialHomeomorph.trans q,(congrArg q heq).trans hv,
    fun t ht => ⟨mem_univ _, (hm t ht).1⟩,fun t ht => (hm t ht).2,
    f.comp hd.contMDiffOn (fun _ ht => ht.2), hd'.comp_contMDiffOn (g.mono fun _ ht => ht.1),?_⟩
  intro t ht
  have ht' : e t ∈ q.source := ht.2
  obtain ⟨hl,hr',hqI⟩ := h (e t) ht'
  refine ⟨hl,hr',?_⟩
  have h₁ := (hd t).mdifferentiableAt (by simp)
  have h₂ := (f.contMDiffAt (q.open_source.mem_nhds ht')).mdifferentiableAt (by simp)
  exact vertical_comp (p := q) (e := e) (t := t) H h₂ h₁ hqI
     (b+t.1) (v - c • z) c (fun _ => rfl)

include hA H in
theorem two_points [Nontrivial V] (x : X) :
    ∃ x' : X, P.f x' = P.f x ∧ x ≠ x' := by
  obtain ⟨W,hW,hw⟩ := local_product (P := P) H hA (P.f x) x (mem_chart_source _ _) univ univ_mem
  obtain ⟨p,hp,hpW,_,_,_,hc⟩ := hw 0 1 one_pos
  obtain ⟨v,hv⟩ := exists_norm_eq V (show (0 : ℝ) ≤ 1/2 by norm_num)
  let b := k (P.f x) (P.f x) - k (P.f x) (P.f x)
  have hb : b ∈ W := mem_of_mem_nhds hW
  have hm : (b,v) ∈ p.source :=
    hpW ⟨hb,by simp [Metric.mem_ball,hv]; norm_num⟩
  have hn : (b,(0 : V)) ∈ p.source := hpW ⟨hb,Metric.mem_ball_self one_pos⟩
  obtain ⟨ha,he,_⟩ := hc _ hm
  refine ⟨p (b,v),(k (P.f x)).injOn ha (mem_chart_source _ _) ?_,?_⟩
  · simpa [b] using he
  · intro h
    have e : (0 : V) = v := congrArg Prod.snd (p.injOn hn hm (hp.trans h))
    rw [← e,norm_zero] at hv
    norm_num at hv

private theorem compat_congr {p q : OpenPartialHomeomorph E X} {L R : Set E} {s : S}
    (h : Compatible (P := P) H s p L) (hr : IsOpen R) (he : EqOn q p R) (hle : R ⊆ L) :
    Compatible (P := P) H s q R := by
  intro t ht
  have hq : (q : E → X) =ᶠ[𝓝 t] p := (hr.eventually_mem ht).mono fun _ hp => he hp
  have hd : D E E q t = D E E p t := hq.mfderiv_eq
  unfold Vertical
  rw [he ht,hd]
  exact h t (hle ht)

private def Auxiliary (H : RealConnection B V P.f) (s : S) (L : Set B) (O : Set X) : Prop :=
  ∃ p : OpenPartialHomeomorph E X,
    RegularPatch E p (L ×ˢ Metric.ball (0 : V) 1) ∧
    MapsTo p (L ×ˢ Metric.ball (0 : V) 1) O ∧ Compatible (P := P) H s p p.source

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ V] [T2Space X]
  [SecondCountableTopology X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
private theorem regular {p : OpenPartialHomeomorph E X} {L : Set E} (h : L ⊆ p.source)
    (f : ContMDiffOn IR IR ∞ p p.source) (g : ContMDiffOn IR IR ∞ p.symm p.target) :
    RegularPatch E p L :=
  ⟨h,f.mono h,g.mono (by rintro _ ⟨t,ht,rfl⟩; exact p.map_source (h ht))⟩

include hA in
private theorem small (s : S) (x : X) (hx : P.f x = s)
    (O : Set X) (ho : O ∈ 𝓝 x) :
    ∃ L : Set B, L ∈ 𝓝 (0 : B) ∧ Auxiliary (P := P) H s L O := by
  have hm : P.f x ∈ (k s).source := hx.symm ▸ mem_chart_source _ _
  obtain ⟨L,hL,hw⟩ := local_product (P := P) H hA s x hm O ho
  obtain ⟨p,_,hd,hm,f,g,hc⟩ := hw 0 1 one_pos
  rw [hx,sub_self] at hL
  exact ⟨L,hL,p,regular hd f g,hm,hc⟩

include hA in
private theorem auxiliary [Nontrivial V] (x : X) :
    ∃ L : Set B, IsOpen L ∧ (0 : B) ∈ L ∧
      ∀ y : X, ∃ O : Set X, Oᶜ ∈ 𝓝 y ∧ Auxiliary (P := P) H (P.f x) L O := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (B × V) X
  obtain ⟨x',hx',hne⟩ := two_points (P := P) H hA x
  obtain ⟨O,T,ho,ht,hco,hct,hd⟩ := t2_separation_compact_nhds hne
  obtain ⟨D,hD,p,hp,hpO,hpc⟩ := small (P := P) H hA _ x rfl O ho
  obtain ⟨W,hW,q,hq,hqT,hqc⟩ := small (P := P) H hA _ x' hx' T ht
  obtain ⟨L,hL,hopen,h0⟩ := mem_nhds_iff.mp (inter_mem hD hW)
  refine ⟨L,hopen,h0,?_⟩
  intro y
  by_cases hy : y ∈ O
  · have sub : L ×ˢ Metric.ball (0 : V) 1 ⊆ W ×ˢ Metric.ball 0 1 :=
      fun _ h => ⟨(hL h.1).2,h.2⟩
    exact ⟨T,hct.isClosed.isOpen_compl.mem_nhds (disjoint_left.mp hd hy),
      q,hq.mono sub,fun _ h => hqT (sub h),hqc⟩
  have sub : L ×ˢ Metric.ball (0 : V) 1 ⊆ D ×ˢ Metric.ball 0 1 :=
    fun _ h => ⟨(hL h.1).1,h.2⟩
  exact ⟨O,hco.isClosed.isOpen_compl.mem_nhds hy,p,hp.mono sub,fun _ h => hpO (sub h),hpc⟩

include hA in
theorem common_domain [Nontrivial V] (x : X) :
    ∃ (L : Set B) (U : Opens E), (0 : B) ∈ L ∧
      (∀ t ∈ U, t.1 ∈ L) ∧
      ∀ y : X, P.f y ∈ (k (P.f x)).source →
        k (P.f x) (P.f y) - k (P.f x) (P.f x) ∈ L →
        ∃ p : OpenPartialHomeomorph E X,
          (↑U : Set E) = p.source ∧ RegularPatch E p p.source ∧
          Compatible (P := P) H (P.f x) p U ∧ ∃ t ∈ U, p t = y := by
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  obtain ⟨L,hL,h0,aux⟩ := auxiliary (P := P) H hA x
  obtain ⟨U,hU,boxes⟩ := atlas_boxes (F := V) L hL
  refine ⟨L,U,h0,fun _ ht => (hU ht).1,?_⟩
  intro y hy hb
  obtain ⟨O,ho,q,hq,hqO,hqc⟩ := aux y
  obtain ⟨W,hW,hw⟩ := local_product (P := P) H hA _ y hy _ ho
  obtain ⟨D,z,r,T,hd,hb',hdw,hr,ht,hdt,he⟩ := boxes _ hb W hW
  obtain ⟨p,hp₀,hp,hpo,f,g,hpc⟩ := hw z r hr
  let M := D ×ˢ Metric.ball z r
  have hM : IsOpen M := hd.prod Metric.isOpen_ball
  have hMW : M ⊆ W ×ˢ Metric.ball z r := fun _ h => ⟨hdw h.1,h.2⟩
  have hT : T ⊆ L ×ˢ Metric.ball (0 : V) 1 :=
    fun _ h => hU (he.symm ▸ Or.inr h)
  have hi : Disjoint (p '' M) (q '' T) := by
    apply disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
    exact hpo (hMW ha) (eq ▸ hqO (hT hb))
  obtain ⟨l,hl,hlr,hlp,hlq⟩ :=
    (regular (hMW.trans hp) f g).union (hq.mono hT) hM ht hdt hi
  refine ⟨l,he.trans hl.symm,hlr,?_,?_⟩
  · intro t hu
    rcases he ▸ (show t ∈ (U : Set E) from hu) with h|h
    · exact compat_congr H hpc hM hlp (hMW.trans hp) t h
    · exact compat_congr H hqc ht hlq (hT.trans hq.1) t h
  · have hm : (k (P.f x) (P.f y) - k (P.f x) (P.f x),z) ∈ M :=
      ⟨hb',Metric.mem_ball_self hr⟩
    exact ⟨_,(show _ ∈ (U : Set E) from he.symm ▸ Or.inl hm),(hlp hm).trans hp₀⟩

omit [T2Space S] [SecondCountableTopology S] in
private theorem center_axis_id (s : S) (v : B) : axisCoord s v = v :=
  DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := s)) v

include hA in
private theorem adapted_positive [Nontrivial V] (x : X) :
    ∃ (U : Opens E) (ι : Type v), Nonempty (AdaptedCoordinates (P := P) H x U ι) := by
  let s := P.f x
  obtain ⟨L,U,h0,hU,h⟩ := common_domain (P := P) H hA x
  let inRegion := fun y : X => P.f y ∈ (chartAt B s).source ∧
    chartAt B s (P.f y) - chartAt B s s ∈ L
  let ι := {y : X // inRegion y}
  choose p hp hr hc ht using (fun y : ι => h y.val y.property.1 y.property.2)
  let c : ChartFamily E X U ι :=
    { p := p
      mem := fun i => (hp i).subset
      smooth := fun i => (hr i).2.1
      smooth_inv := fun i => (hr i).inv }
  have covers (y : X) : c.Covers y ↔ inRegion y := by
    constructor
    · rintro ⟨i,t,hu,rfl⟩
      obtain ⟨h₁,h₂,_⟩ := hc i t hu
      refine ⟨h₁,?_⟩
      change chartAt B (P.f x) (P.f (p i t)) - chartAt B (P.f x) (P.f x) ∈ L
      rw [h₂,add_sub_cancel_left]
      exact hU t hu
    · intro hy
      exact ⟨⟨y,hy⟩,ht ⟨y,hy⟩⟩
  have center : c.Covers x := (covers x).mpr ⟨mem_chart_source _ _,by simpa [s] using h0⟩
  have region (y : X) (hy : c.Covers y) : P.f y ∈ (chartAt B s).source :=
    ((covers y).mp hy).1
  have sat (y : X) (hy : c.Covers y) (z : X) (he : P.f z = P.f y) : c.Covers z := by
    rw [covers]
    unfold inRegion
    rw [he]
    exact (covers y).mp hy
  have adapt (i : ι) (t : E) (hu : t ∈ U) :
      chartAt B s (P.f (c.p i t)) = chartAt B s s + axisCoord s t.1 := by
    rw [center_axis_id]
    exact (hc i t hu).2.1
  exact ⟨U,ι,⟨⟨c,center,region,sat,adapt,fun i t hu => (hc i t hu).2.2⟩⟩⟩

omit [NormedSpace ℂ V] [SecondCountableTopology Y] [T2Space Y] [FiniteDimensional ℝ V]
  [IsManifold 𝓘(ℝ,V) ∞ Y] in
private theorem subsingleton_fiber [PreconnectedSpace Y] [Subsingleton V] :
    Subsingleton Y := by
  have : DiscreteTopology Y := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro y
    let e := chartAt V y
    have hy : y ∈ e.source := mem_chart_source _ _
    have he : e.source = {y} := by
      ext z
      exact ⟨fun hz => e.injOn hz hy (Subsingleton.elim _ _),
        fun hz => (Set.mem_singleton_iff.mp hz).symm ▸ hy⟩
    exact he ▸ e.open_source
  exact ⟨fun x y => isPreconnected_univ.subsingleton (mem_univ x) (mem_univ y)⟩

private theorem projection_injective [PreconnectedSpace Y] [Subsingleton V] :
    Function.Injective P.f := by
  have : Subsingleton Y := subsingleton_fiber (V := V)
  intro x y h
  obtain ⟨U,e,hu,he⟩ := P.locallyTrivial (P.f x)
  have hx : x ∈ e.source := he.source_eq.symm ▸ (show x ∈ P.f ⁻¹' U from hu)
  have hy : y ∈ e.source := by rw [he.source_eq]; exact show P.f y ∈ U from h ▸ hu
  apply e.injOn hx hy
  exact Prod.ext ((he.over_base x hx).trans (h.trans (he.over_base y hy).symm))
    (Subsingleton.elim _ _)

include hA in
/-- In dimension zero the connected fiber is a singleton, so a single chart
is already saturated. -/
theorem at_point [PreconnectedSpace Y] (x : X) :
    ∃ (U : Opens E) (ι : Type v), Nonempty (AdaptedCoordinates (P := P) H x U ι) := by
  by_cases h : Nontrivial V
  · exact adapted_positive H hA x
  have : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
  obtain ⟨W,hW,hw⟩ := local_product (P := P) H hA (P.f x) x (mem_chart_source _ _) univ univ_mem
  obtain ⟨p,he,hp,_,hf,hi,hc⟩ := hw 0 1 one_pos
  let U : Opens E := ⟨p.source,p.open_source⟩
  let c : ChartFamily E X U PUnit.{v+1} :=
    { p := fun _ => p
      mem := fun _ => subset_rfl
      smooth := fun _ => hf
      smooth_inv := fun _ => hi }
  refine ⟨U,_,⟨⟨c,⟨PUnit.unit,_,hp ⟨mem_of_mem_nhds hW,Metric.mem_ball_self one_pos⟩,he⟩,
    ?_,?_,?_,fun _ t ht => (hc t ht).2.2⟩⟩⟩
  · rintro _ ⟨i,t,ht,rfl⟩
    exact (hc t ht).1
  · intro y hy z hz
    exact (projection_injective (P := P) hz).symm ▸ hy
  · intro i t ht
    rw [center_axis_id]
    exact (hc t ht).2.1

end RelativeAtlas

/-- A vertically holomorphic smooth atlas gives saturated families on
common domains without any compactness assumption on the fibers. -/
theorem adapted_of_relative_atlas [PreconnectedSpace Y]
    (hA : ∀ y : X, ∃ c : Adapted (B := B) (V := V) P.f P.J, y ∈ c.total.source)
    (H : RealConnection B V P.f) :
    ∃ (U : X → Opens E) (ι : X → Type v),
      Nonempty ((x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x)) := by
  choose U ι h using RelativeAtlas.at_point (P := P) H hA
  exact ⟨U,ι,⟨fun x => Classical.choice (h x)⟩⟩

/-- The special case of adapted local coordinates obtained in the preferred
chart of the base. -/
theorem adapted_of_relative [PreconnectedSpace Y]
    (hA : ∀ y : X, ∃ c : Adapted (B := B) (V := V) P.f P.J,
      y ∈ c.total.source ∧ c.base = chartAt B (P.f y))
    (H : RealConnection B V P.f) :
    ∃ (U : X → Opens E) (ι : X → Type v),
      Nonempty ((x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x)) := by
  apply adapted_of_relative_atlas (P := P) _ H
  intro y
  obtain ⟨c,hc,_⟩ := hA y
  exact ⟨c,hc⟩

end NonlinearBKNMorphism.Graphs.Hamiltonian
