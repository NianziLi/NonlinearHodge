import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveSubmersion

/-!
# Sections through points and surjectivity of the tangent map

Hold the homogeneous column fixed in a local frame. This gives a
holomorphic section through each chosen point. The differential
of the section is a right inverse for the differential of the
projection.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples DegreeChange
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "J" => 𝓘(ℂ,ℂ)
local notation "F" => (ℂ × ℂ)

local notation "M" => ((ℂ × ℂ) × ℂ)
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)

local notation "K" => 𝓘(ℂ,M)
local notation "P" => (ModelWithCorners.prod J J)
local notation "V" => (ModelWithCorners.prod P 𝓘(ℂ,F))


variable [IsManifold J ∞ S]

theorem proj_section (p : A.Projective) :
    ∃ g : S × Square.Torus → A.Projective, g (A.proj p) = p ∧
      ContMDiffAt P K ∞ g (A.proj p) ∧ A.proj ∘ g =ᶠ[𝓝 (A.proj p)] id := by
  obtain ⟨i,s,z,v,hi,hv,rfl⟩ := A.project_surjective p
  let g := fun x : S × Square.Torus => A.project i x.1 (Square.chart z x.2) v
  let x := (s,Square.π z)
  have ht := projection_mem (center_mem z)
  have hr := chart_reads (center_mem z)
  refine ⟨g,?_,?_,?_⟩
  · change A.project i s (Square.chart z (Square.π z)) v = _
    rw [hr]
  · have h₁ : ContMDiffAt P J ∞ Prod.fst x := contMDiffAt_fst
    have h₂ : ContMDiffAt P J ∞ Prod.snd x := contMDiffAt_snd
    have hf := h₁.prodMk ((chart_hol z ht).comp x h₂)
    have h₃ : ContMDiffAt P 𝓘(ℂ,F) ∞ (fun _ => v) x := contMDiffAt_const
    have hh := A.project_hol i s hi (Square.chart z (Square.π z)) hv
    have he := hh.comp x (hf.prodMk h₃)
    exact he
  · filter_upwards [(continuousAt_snd (p := x)).eventually
      ((Square.chart z).open_source.eventually_mem ht)] with y hy
    exact Prod.ext rfl (Square.chart_right z hy)

theorem base_section (p : A.Projective) :
    ∃ g : S → A.Projective, g (A.base p) = p ∧
      ContMDiffAt J K ∞ g (A.base p) ∧ A.base ∘ g = id := by
  obtain ⟨i,s,z,v,hi,hv,rfl⟩ := A.project_surjective p
  refine ⟨fun t => A.project i t z v,rfl,?_,rfl⟩
  have h₁ : ContMDiffAt J J ∞ id s := contMDiffAt_id
  have h₂ : ContMDiffAt J J ∞ (fun _ => z) s := contMDiffAt_const
  have h₃ : ContMDiffAt J 𝓘(ℂ,F) ∞ (fun _ => v) s := contMDiffAt_const
  have he := (A.project_hol i s hi z hv).comp s ((h₁.prodMk h₂).prodMk h₃)
  exact he

theorem proj_mfderiv_surjective (p : A.Projective) :
    Function.Surjective (mfderiv K P A.proj p) := by
  obtain ⟨g,hg,hs,he⟩ := A.proj_section p
  have hm := he.mfderiv_eq (I := P) (I' := P)
  rw [mfderiv_comp _ ((A.proj_hol _).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)),mfderiv_id] at hm
  have ht : Function.Surjective (mfderiv K P A.proj (g (A.proj p))) := by
    intro v
    exact ⟨mfderiv P K g (A.proj p) v,DFunLike.congr_fun hm v⟩
  rwa [hg] at ht

theorem base_mfderiv_surjective (p : A.Projective) :
    Function.Surjective (mfderiv K J A.base p) := by
  obtain ⟨g,hg,hs,he⟩ := A.base_section p
  have hm := mfderiv_comp (A.base p) ((A.base_hol (g (A.base p))).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  rw [he,mfderiv_id] at hm
  have ht : Function.Surjective (mfderiv K J A.base (g (A.base p))) := by
    intro v
    exact ⟨mfderiv J K g (A.base p) v,DFunLike.congr_fun hm.symm v⟩
  rwa [hg] at ht

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
