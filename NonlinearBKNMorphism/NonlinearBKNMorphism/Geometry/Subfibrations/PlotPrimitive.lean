import NonlinearBKNMorphism.Geometry.Coupling.ContractionRegularity
import NonlinearBKNMorphism.Geometry.Coupling.ParametricPrimitive
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Primitives in a smoothly varying fiber parametrization

When a smooth two-form contracts with a smooth field to an exact form
in each fiber, normalize the primitive at a fixed point of the parameter
space of the fiber. The resulting functions vary smoothly even when
that space has infinite volume or the parameter map drops rank.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Set Filter
open scoped Manifold ContDiff Topology

variable {B V A M X Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace X] [ChartedSpace A X] [IsManifold 𝓘(ℝ,A) ∞ X]
    [TopologicalSpace M] [ChartedSpace B M] [IsManifold 𝓘(ℝ,B) ∞ M]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [PreconnectedSpace Y]
    {W : Subfibrations.TwoForm A X} (hw : Subfibrations.SmoothTwo W)
    {ξ : (x : X) → TangentSpace 𝓘(ℝ,A) x}

local notation "IA" => 𝓘(ℝ,A)
local notation "IV" => 𝓘(ℝ,V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,B × V)

include hw

theorem anchored_plot {U : Set B} (ho : IsOpen U) (i : B × Y → X)
    (hi : ContMDiffOn ((IB).prod IV) IA ∞ i (U ×ˢ univ))
    (hξ : ∀ s ∈ U, ∀ y : Y, ContMDiffAt IA ((IA).prod IA) ∞
      (fun x => (⟨x,ξ x⟩ : TangentBundle IA X)) (i (s,y)))
    (F : B → Y → ℝ)
    (hd : ∀ s ∈ U, MDifferentiable IV IR (F s))
    (he : ∀ s ∈ U, ∀ y v, D V ℝ (F s) y v =
      -val W (i (s,y)) ![ξ (i (s,y)), D V A (i ∘ Prod.mk s) y v])
    (o : Y) :
    ContMDiffOn ((IB).prod IV) IR ∞
      (fun p : B × Y => F p.1 p.2 - F p.1 o) (U ×ˢ univ) := by
  refine parametric_primitive ho F hd ?_ o
  intro y
  let k := chartAt V y
  let J (p : B × V) := i (p.1,k.symm p.2)
  let L := ContinuousLinearMap.inr ℝ B V
  have hp : ContMDiffOn IJ IA ∞ J (U ×ˢ k.target) := by
    intro t ht
    have hm : ContMDiffAt IJ IB ∞ Prod.fst t :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
    have hs : ContMDiffAt IJ IV ∞ Prod.snd t :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
    have hk : ContMDiffAt IV IV ∞ k.symm t.2 :=
      contMDiffOn_chart_symm.contMDiffAt (k.open_target.mem_nhds ht.2)
    exact ((hi.contMDiffAt ((ho.prod isOpen_univ).mem_nhds
      (show (t.1,k.symm t.2) ∈ U ×ˢ univ from ⟨ht.1,trivial⟩))).comp t
        (hm.prodMk (hk.comp t hs))).contMDiffWithinAt
  have hC := smooth_contraction_plot hw (ho.prod k.open_target) hp
    (ξ := ξ) (fun t ht => hξ t.1 ht.1 _)
  apply ((hC.clm_comp (contDiffOn_const (c := L))).neg).congr
  rintro ⟨b,w⟩ ⟨hb,hw'⟩
  have ht : (b,w) ∈ U ×ˢ k.target := ⟨hb,hw'⟩
  have hm : HasFDerivAt (Prod.mk b) L w :=
    (hasFDerivAt_const b w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w)
  have hj := (hp.contMDiffAt ((ho.prod k.open_target).mem_nhds ht)).mdifferentiableAt (by simp)
  have hj' := mfderiv_comp w (f := Prod.mk b) (g := J) hj hm.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv (f := Prod.mk b),hm.fderiv] at hj'
  have hk : MDifferentiableAt IV IV k.symm w :=
    (mdifferentiable_chart y).symm.mdifferentiableAt hw'
  have hc := mfderiv_comp w (hd b hb _) hk
  rw [mfderiv_eq_fderiv] at hc
  have hs : ContMDiffAt IV ((IB).prod IV) ∞ (Prod.mk b) (k.symm w) :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have hg := ((hi.contMDiffAt ((ho.prod isOpen_univ).mem_nhds
    (show (b,k.symm w) ∈ U ×ˢ univ from ⟨hb,trivial⟩))).comp (f := Prod.mk b)
      (k.symm w) hs).mdifferentiableAt (by simp)
  have hgi := mfderiv_comp w hg hk
  apply ContinuousLinearMap.ext
  intro v
  refine (DFunLike.congr_fun hc v).trans ((he b hb _ _).trans ?_)
  have e : D V A (i ∘ Prod.mk b) (k.symm w) (D V V k.symm w v) =
      D (B × V) A J (b,w) (L v) :=
    (DFunLike.congr_fun hgi v).symm.trans (DFunLike.congr_fun hj' v)
  erw [e]
  rfl

variable {U : Set M} (ho : IsOpen U) (i : M × Y → X)
    (hi : ContMDiffOn ((𝓘(ℝ,B)).prod 𝓘(ℝ,V)) 𝓘(ℝ,A) ∞ i (U ×ˢ univ))
    (hξ : ∀ s ∈ U, ∀ y : Y, ContMDiffAt 𝓘(ℝ,A) ((𝓘(ℝ,A)).prod 𝓘(ℝ,A)) ∞
      (fun x => (⟨x,ξ x⟩ : TangentBundle 𝓘(ℝ,A) X)) (i (s,y)))
    (F : M → Y → ℝ)
    (hd : ∀ s ∈ U, MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,ℝ) (F s))
    (he : ∀ s ∈ U, ∀ y v, D V ℝ (F s) y v =
      -val W (i (s,y)) ![ξ (i (s,y)), D V A (i ∘ Prod.mk s) y v])
    (o : Y)

include ho hi hξ hd he

theorem anchored_plot_at (z : M) (hz : z ∈ U) (y : Y) :
    ContMDiffAt ((IV).prod IB) IR ∞
      (fun p : Y × M => F p.2 p.1 - F p.2 o) (y,z) := by
  let k := chartAt B z
  have hk : z ∈ k.source := mem_chart_source _ _
  let T := k.target ∩ k.symm ⁻¹' U
  have ht : IsOpen T := k.symm.continuousOn.isOpen_inter_preimage k.open_target ho
  have ht₀ : k z ∈ T := ⟨k.map_source hk,by change k.symm (k z) ∈ U; rwa [k.left_inv hk]⟩
  let j (t : B × Y) := i (k.symm t.1,t.2)
  have hj : ContMDiffOn ((IB).prod IV) IA ∞ j (T ×ˢ univ) := by
    intro t h
    have hs : ContMDiffAt IB IB ∞ k.symm t.1 :=
      contMDiffOn_chart_symm.contMDiffAt (k.open_target.mem_nhds h.1.1)
    exact ((hi.contMDiffAt ((ho.prod isOpen_univ).mem_nhds
      (show (k.symm t.1,t.2) ∈ U ×ˢ univ from ⟨h.1.2,trivial⟩))).comp t
        ((hs.comp t contMDiffAt_fst).prodMk contMDiffAt_snd)).contMDiffWithinAt
  have hf := anchored_plot hw ht j hj (ξ := ξ) (fun b h => hξ _ h.2) (F ∘ k.symm)
    (fun b h => hd _ h.2) (fun b h => he _ h.2) o
  have hc : ContMDiffAt IB IB ∞ k z :=
    contMDiffOn_chart.contMDiffAt (k.open_source.mem_nhds hk)
  have hc' : ContMDiffAt ((IV).prod IB) ((IB).prod IV) ∞
      (fun t : Y × M => (k t.2,t.1)) (y,z) :=
    (hc.comp (y,z) contMDiffAt_snd).prodMk contMDiffAt_fst
  apply ((hf.contMDiffAt ((ht.prod isOpen_univ).mem_nhds
    (show (k z,y) ∈ T ×ˢ univ from ⟨ht₀,trivial⟩))).comp (y,z) hc').congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually
    (k.open_source.eventually_mem hk)] with t ht'
  simp only [Function.comp_apply,k.left_inv ht']

/-- Extend an anchored family to all parameters while preserving the primitive
in a single neighborhood independent of the fiber point. -/
theorem extend_anchored_plot [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ B]
    (z : M) (hz : z ∈ U) :
    ∃ a : Y × M → ℝ, ContMDiff ((IV).prod IB) IR ∞ a ∧
      (∀ t, a (o,t) = 0) ∧ ∀ᶠ t in 𝓝 z, ∀ y, a (y,t) = F t y - F t o := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace B M
  obtain ⟨χ,hzero,hone,_⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed IB (n := ⊤)
      ho.isClosed_compl (isClosed_singleton (x := z)) (by simpa using hz)
  refine ⟨fun q => χ q.2 * (F q.2 q.1 - F q.2 o),?_,fun _ => by simp,?_⟩
  · rintro ⟨y,t⟩
    by_cases h : t ∈ U
    · exact ((χ.contMDiff t).comp (y,t) contMDiffAt_snd).mul
        (anchored_plot_at hw ho i hi hξ F hd he o t h y)
    · apply contMDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually
        (hzero.filter_mono (nhds_le_nhdsSet (show t ∈ Uᶜ from h)))] with q hq
      simp [hq]
  · have hχ : ∀ᶠ t in 𝓝 z, χ t = 1 := by simpa using hone
    filter_upwards [hχ] with t ht'
    simp [ht']

end NonlinearBKNMorphism.Coupling.Global
