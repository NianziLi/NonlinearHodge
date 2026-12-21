import NonlinearBKNMorphism.Geometry.Coupling.ContractionRegularity
import NonlinearBKNMorphism.Geometry.Coupling.FiberMeasureFamily

/-!
# Smoothness of the normalized comoment on a family of slices

Only the family of inclusions is required to be smooth. Primitives
can be initially chosen independently on distinct fibers.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MeasureTheory Set Subfibrations
open scoped Manifold ContDiff

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [TopologicalSpace Y] [ChartedSpace V Y]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm (B × V) X}

namespace FiberSlice

open Filter
open scoped Topology

variable [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,V) 1 Y] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

local instance smoothComomentManifold : IsManifold 𝓘(ℝ,V) ∞ Y := Graphs.realBaseSmooth V Y
local instance smoothComomentRank : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V


variable [ChartedSpace B S] [FiniteDimensional ℝ B]
    [IsManifold 𝓘(ℝ,B × V) ∞ X] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    (Z : ∀ s, FiberSlice V Y f s W) {U : Set B} {i : B → S}
    (ho : IsOpen U) (hw : Subfibrations.SmoothTwo W)
    (hs : ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,B × V) ∞
      (fun p : B × Y => (Z (i p.1)).incl p.2) (U ×ˢ univ))
    {ξ : (x : X) → TangentSpace 𝓘(ℝ,B × V) x}
    {r : S} (hi : ∀ t ∈ U, i t ∈ (chartAt B r).source)
    (hξ : (comoment Z).Admissible ξ r)

include ho hw hs hi hξ

local notation "E" => B × V

omit [T2Space Y] in
theorem smooth_contraction_family (y : Y) :
    ContDiffOn ℝ ∞ (fun p : B × V =>
      ((Z (i p.1)).contraction (FiberComoment.along f ξ (i p.1)) ((chartAt V y).symm p.2)).comp
        (D V V (chartAt V y).symm p.2)) (U ×ˢ (chartAt V y).target) := by
  let e := chartAt V y
  let J := fun p : B × V => (Z (i p.1)).incl (e.symm p.2)
  have hJ : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ J (U ×ˢ e.target) := by
    have h₁ : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ Prod.fst (U ×ˢ e.target) :=
      contMDiffOn_iff_contDiffOn.mpr contDiff_fst.contDiffOn
    have h₂ : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,V) ∞ Prod.snd (U ×ˢ e.target) :=
      contMDiffOn_iff_contDiffOn.mpr contDiff_snd.contDiffOn
    have h₃ : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e.symm e.target := contMDiffOn_chart_symm
    exact hs.comp (h₁.prodMk (h₃.comp h₂ (fun _ h => h.2))) (fun _ h => ⟨h.1, mem_univ _⟩)
  let L := ContinuousLinearMap.inr ℝ B V
  have hvel (z : B × V) (hz : z ∈ U ×ˢ e.target) :
      ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
        (fun x => (⟨x,ξ x⟩ : TangentBundle 𝓘(ℝ,E) X)) (J z) :=
    (hξ (J z) (by dsimp [J]; rw [(Z (i z.1)).projects]; exact hi z.1 hz.1)).1
  have hC := smooth_contraction_plot hw (ho.prod e.open_target) hJ hvel
  apply ((hC.clm_comp (contDiffOn_const (c := L))).neg).congr
  rintro ⟨s,z⟩ ⟨hu,hz⟩
  have ht : (s,z) ∈ U ×ˢ e.target := ⟨hu,hz⟩
  have hmk : HasFDerivAt (Prod.mk s) L z :=
    (hasFDerivAt_const s z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have hj := (hJ.contMDiffAt ((ho.prod e.open_target).mem_nhds ht)).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) (Prod.mk s) z :=
    hmk.differentiableAt.mdifferentiableAt
  have he : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) e.symm z :=
    (mdifferentiable_chart _).symm.mdifferentiableAt hz
  have hι : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) (Z (i s)).incl (e.symm z) :=
    ((Z (i s)).smooth _).mdifferentiableAt (by simp)
  have eq := mfderiv_comp z (f := Prod.mk s) (g := J) hj hm
  rw [mfderiv_eq_fderiv (f := Prod.mk s), hmk.fderiv] at eq
  have ee : D V E ((Z (i s)).incl ∘ e.symm) z = (D E E J (s,z)).comp L := eq
  ext v
  change -val W (J (s,z)) ![ξ (J (s,z)), D V E (Z (i s)).incl (e.symm z) (D V V e.symm z v)] =
    -val W (J (s,z)) ![ξ (J (s,z)), D E E J (s,z) (L v)]
  have h₀ := mfderiv_comp z hι he
  have h₁ : D V E (Z (i s)).incl (e.symm z) (D V V e.symm z v) =
      D E E J (s,z) (L v) :=
    (DFunLike.congr_fun h₀ v).symm.trans (DFunLike.congr_fun ee v)
  rw [h₁]

theorem smooth_comoment_family :
    ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞
      (fun p : B × Y => (comoment Z).value ξ ((Z (i p.1)).incl p.2)) (U ×ˢ univ) := by
  have hm := smoothMeasureFamily (fun s => Z (i s)) ho hw hs
  refine hm.normalized ho (F := fun t => (comoment Z).value ξ ∘ (Z (i t)).incl)
    (η := fun t => (Z (i t)).contraction (FiberComoment.along f ξ (i t)))
    (fun t ht => value_normalized Z ξ ?_) (smooth_contraction_family Z ho hw hs hi hξ)
  let y := Classical.choice (inferInstance : Nonempty Y)
  have ha := (hξ ((Z (i t)).incl y) (by rw [(Z (i t)).projects]; exact hi t ht)).2
  rw [(Z (i t)).projects] at ha
  exact ha

end FiberSlice
end NonlinearBKNMorphism.Coupling.Global

