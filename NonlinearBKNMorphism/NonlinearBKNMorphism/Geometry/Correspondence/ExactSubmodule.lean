import Mathlib.Topology.ContinuousMap.Compact
import NonlinearBKNMorphism.Geometry.Correspondence.PotentialDisks

/-! # Restrictions of globally exact forms to a family of charts -/

noncomputable section

open NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Vanishing.Scalar

attribute [local instance] covectorReal covectorTower covectorManifold

universe u
variable {Y : ComplexManifold.{u}} {ι : Type*}
local notation "E" => Y.model
local notation "X" => Y.carrier

private theorem potential_chart_smooth (f : X → ℂ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ f) (p : X) (x : E)
    (hx : x ∈ (chartAt E p).target) :
    ContDiffAt ℝ ∞ (f ∘ (chartAt E p).symm) x := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact (hf _).comp x ((contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := ∞) (x := p)).contMDiffAt
    ((chartAt E p).open_target.mem_nhds hx))

private theorem potential_bar_smul (a : ℂ) (L : E →L[ℝ] ℂ) :
    barPart (a • L) = a • barPart L := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [barPart_apply, smul_apply, smul_eq_mul]
  ring

variable (p : ι → Y.carrier) (K : ι → Set Y.model)
    (hk : ∀ i, K i ⊆ (chartAt Y.model (p i)).target)

/-- Families of coordinate covectors obtained from the antiholomorphic
differential of one globally defined smooth complex-valued potential. -/
def exactSubmodule : Submodule ℂ (∀ i, C(↥(K i), E →L[ℝ] ℂ)) where
  carrier := {F | ∃ f : X → ℂ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ f ∧
      ∀ i (x : K i), F i x = barPart (fderiv ℝ (f ∘ (chartAt E (p i)).symm) x.val)}
  zero_mem' := by
    refine ⟨fun _ => 0, contMDiff_const, ?_⟩
    intro i x
    change 0 = barPart (fderiv ℝ (fun _ : E => (0 : ℂ)) x.val)
    rw [fderiv_const_apply, ← barPartCLM_apply, map_zero]
  add_mem' := by
    rintro F G ⟨f,hf,hF⟩ ⟨g,hg,hG⟩
    refine ⟨f + g, hf.add hg, ?_⟩
    intro i x
    have df := (potential_chart_smooth (Y := Y) f hf (p i) x (hk i x.property)).differentiableAt
      (by simp)
    have dg := (potential_chart_smooth (Y := Y) g hg (p i) x (hk i x.property)).differentiableAt
      (by simp)
    change F i x + G i x = barPart (fderiv ℝ
      ((f ∘ (chartAt E (p i)).symm) + (g ∘ (chartAt E (p i)).symm)) x.val)
    rw [hF, hG, fderiv_add df dg, ← barPartCLM_apply, ← barPartCLM_apply,
      ← barPartCLM_apply, map_add]
  smul_mem' := by
    rintro a F ⟨f,hf,hF⟩
    have ha : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun z : ℂ => a • z) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id)
    refine ⟨a • f, ha.comp hf, ?_⟩
    intro i x
    have df := (potential_chart_smooth (Y := Y) f hf (p i) x (hk i x.property)).differentiableAt
      (by simp)
    change a • F i x = barPart (fderiv ℝ (a • (f ∘ (chartAt E (p i)).symm)) x.val)
    rw [hF, fderiv_const_smul df, potential_bar_smul]

theorem mem_exactSubmodule_iff (F : ∀ i, C(↥(K i), E →L[ℝ] ℂ)) :
    F ∈ exactSubmodule (Y := Y) p K hk ↔
      ∃ f : X → ℂ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ f ∧
        ∀ i (x : K i), F i x = barPart (fderiv ℝ (f ∘ (chartAt E (p i)).symm) x.val) :=
  Iff.rfl

/-- Every smooth potential yields a continuous family of exact covectors
on the prescribed chart domains, with no compactness assumption. -/
theorem exactSubmodule_mem (f : X → ℂ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ f) :
    ∃ F ∈ exactSubmodule (Y := Y) p K hk, ∀ i (x : K i),
      F i x = barPart (fderiv ℝ (f ∘ (chartAt E (p i)).symm) x.val) := by
  let F : ∀ i, C(↥(K i), E →L[ℝ] ℂ) := fun i =>
    ⟨fun x => barPartCLM (fderiv ℝ (f ∘ (chartAt E (p i)).symm) x.val), by
       rw [continuous_iff_continuousAt]
       intro x
       have hd := (potential_chart_smooth (Y := Y) f hf (p i) x (hk i x.property)).continuousAt_fderiv
         (by simp)
       exact (barPartCLM («E» := E)).continuous.continuousAt.comp
         (hd.comp (f := fun y : K i => y.val) continuous_subtype_val.continuousAt)⟩
  exact ⟨F, ⟨f,hf,fun _ _ => rfl⟩, fun _ _ => rfl⟩

end NonlinearBKNMorphism.ProjectiveMonodromy
