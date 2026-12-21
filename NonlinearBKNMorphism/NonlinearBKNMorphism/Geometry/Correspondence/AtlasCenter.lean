import NonlinearBKNMorphism.Geometry.Correspondence.PathAxes
import NonlinearBKNMorphism.Geometry.Graphs.PreferredCover

/-!
# Relative coordinates over a prescribed base chart

A point of a nearby fiber is assigned a product chart using the
specified chart on the base. The vertical ball can be independently
translated and scaled without changing the domain on the base.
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
  {P : ComplexFiberBundleOver B V X S Y} {J : TotalJ P}

local instance boxBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance boxRealBase : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local notation "E" => B × V
local notation "IR" => 𝓘(ℝ,B × V)
local notation "IC" => 𝓘(ℂ,B × V)

open Suspension.PathCover


namespace LocalAtlas

variable (A : BaseCover J) (hA : A.toCover.Smooth)
set_option maxHeartbeats 1000000
local notation "k" => chartAt B

def Compatible (I : TotalJ P) (s : S) (p : OpenPartialHomeomorph (B × V) X)
    (L : Set (B × V)) : Prop :=
  ∀ t ∈ L, P.f (p t) ∈ (k s).source ∧ k s (P.f (p t)) = k s s + t.1 ∧
    ∀ a : B × V, D (B × V) (B × V) p t (Complex.I • a) =
      I.endomorphism (p t) (D (B × V) (B × V) p t a)


omit [FiniteDimensional ℝ V] [T2Space S] [SecondCountableTopology S] in
private theorem changeBase (s t : S) :
    let e := ((k s).symm.trans (k t)).prod (OpenPartialHomeomorph.refl V)
    ContMDiffOn IC IC ∞ e e.source := by
  let _ := Subfibrations.complexAtlasSmooth B S
  have h : ContMDiffOn 𝓘(ℂ,B) 𝓘(ℂ,B) ∞ ((k s).symm.trans (k t))
      ((k s).symm.trans (k t)).source :=
    contMDiffOn_chart.comp (contMDiffOn_chart_symm.mono fun _ hz => hz.1) (fun _ hz => hz.2)
  exact contMDiffOn_iff_contDiffOn.mpr
    ((contMDiffOn_iff_contDiffOn.mp h).prodMap (contDiff_id.contDiffOn (s := Set.univ)))

include hA in
private theorem point (s : S) (y : X) (hy : P.f y ∈ (k s).source) :
    ∃ (p : OpenPartialHomeomorph E X) (v : V),
      (k s (P.f y),v) ∈ p.source ∧ p (k s (P.f y),v) = y ∧
      ContMDiffOn IR IR ∞ p p.source ∧ ContMDiffOn IR IR ∞ p.symm p.target ∧
      ∀ t ∈ p.source, P.f (p t) ∈ (k s).source ∧ k s (P.f (p t)) = t.1 ∧
        ∀ a : E, D E E p t (Complex.I • a) = J.endomorphism (p t) (D E E p t a) := by
  let c := A.atPoint y
  let e := ((k s).symm.trans (k (P.f y))).prod (OpenPartialHomeomorph.refl V)
  let p := e.trans c.e.symm
  have hz : y ∈ c.e.source := A.mem y
  let q := (k s (P.f y),(c.e y).2)
  have hq : e q = c.e y := by
    change (k (P.f y) ((k s).symm (k s (P.f y))), (c.e y).2) = c.e y
    rw [(k s).left_inv hy]
    exact Prod.ext (A.projects y y hz).2.symm rfl
  have he : ContMDiffOn IC IC ∞ e e.source := changeBase s (P.f y)
  have he' : ContMDiffOn IC IC ∞ e.symm e.target := changeBase (P.f y) s
  have hd : ContMDiffOn IR IR ∞ e e.source :=
    contMDiffOn_iff_contDiffOn.mpr ((contMDiffOn_iff_contDiffOn.mp he).restrict_scalars ℝ)
  have hd' : ContMDiffOn IR IR ∞ e.symm e.target :=
    contMDiffOn_iff_contDiffOn.mpr ((contMDiffOn_iff_contDiffOn.mp he').restrict_scalars ℝ)
  refine ⟨p,q.2,⟨⟨⟨(k s).map_source hy,?_⟩,mem_univ _⟩,?_⟩,
    (congrArg c.e.symm hq).trans (c.e.left_inv hz),?_,?_,?_⟩
  · change (k s).symm (k s (P.f y)) ∈ (k (P.f y)).source
    rw [(k s).left_inv hy]
    exact mem_chart_source _ _
  · change e q ∈ c.e.target
    rw [hq]
    exact c.e.map_source hz
  · exact (c.smooth_symm (hA y)).comp (hd.mono fun _ h => h.1) (fun _ h => h.2)
  · exact hd'.comp ((hA y).mono fun _ h => h.1) (fun _ h => h.2)
  intro t ht
  have ht₁ : t ∈ e.source := ht.1
  have ht₂ : e t ∈ c.e.target := ht.2
  have hl : t.1 ∈ (k s).target := ht₁.1.1
  have hr : (k s).symm t.1 ∈ (k (P.f y)).source := ht₁.1.2
  obtain ⟨hf,hh⟩ := A.projects y _ (c.e.map_target ht₂)
  have hw : P.f (p t) = (k s).symm t.1 := by
    apply (k (P.f y)).injOn hf hr
    exact hh.symm.trans (congrArg Prod.fst (c.e.right_inv ht₂))
  refine ⟨hw.symm ▸ (k s).map_target hl, (congrArg (k s) hw).trans ((k s).right_inv hl),?_⟩
  intro a
  have h₁ := (hd.contMDiffAt (e.open_source.mem_nhds ht₁)).mdifferentiableAt (by simp)
  have h₂ := (c.inverse _ ht₂).mdifferentiableAt one_ne_zero
  have hI : realD E E e t (Complex.I • a) = Complex.I • realD E E e t a :=
    Subfibrations.complexJ_mfderiv
      ((he.contMDiffAt (e.open_source.mem_nhds ht₁)).mdifferentiableAt (by simp)) h₁ a
  change realD E E (c.e.symm ∘ e) t (Complex.I • a) =
    J.endomorphism (c.e.symm (e t)) (realD E E (c.e.symm ∘ e) t a)
  rw [realD_comp t h₂ h₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hI, c.cr_inv ht₂]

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
        Compatible J s p p.source := by
  obtain ⟨q,v,hq,hv,f,g,h⟩ := point A hA s y hy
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
  intro u
  have h₁ := (hd t).mdifferentiableAt (by simp)
  have h₂ := (f.contMDiffAt (q.open_source.mem_nhds ht')).mdifferentiableAt (by simp)
  have hI : realD E E e t (Complex.I • u) = Complex.I • realD E E e t u :=
    Subfibrations.complexJ_mfderiv ((he.contMDiff t).mdifferentiableAt (by simp)) h₁ u
  change realD E E (q ∘ e) t (Complex.I • u) =
    J.endomorphism (q (e t)) (realD E E (q ∘ e) t u)
  rw [realD_comp t h₂ h₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hI]
  exact hqI _

include hA in
theorem two_points [Nontrivial V] (x : X) :
    ∃ x' : X, P.f x' = P.f x ∧ x ≠ x' := by
  obtain ⟨W,hW,hw⟩ := local_product A hA (P.f x) x (mem_chart_source _ _) univ univ_mem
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

end LocalAtlas
end NonlinearBKNMorphism.Graphs.Hamiltonian
