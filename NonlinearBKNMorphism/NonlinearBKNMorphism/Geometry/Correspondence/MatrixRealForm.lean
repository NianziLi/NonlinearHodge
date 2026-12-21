import NonlinearBKNMorphism.Geometry.Correspondence.ImmersionTangent
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixAmbient
import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism
import NonlinearBKNMorphism.Geometry.Correspondence.CompactConjugation

/-!
# Compact real forms in a smooth presentation

The definition of a reductive representation uses derivatives of paths
in the affine matrix space. In an immersed Lie group model, compactness
of the subgroup and faithfulness of the matrix representation give a
topological embedding of the subgroup. Its ambient path derivatives are
exactly the image of the differential of its embedding. This yields the
real form on the abstract Lie algebra of the model.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Coupling.Global Coupling.Associated Suspension

namespace CompactConjugation

variable {G : ReductiveGroup} {K : Subgroup G.Points}
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [TopologicalSpace G.Points] [ChartedSpace E G.Points] [IsManifold 𝓘(ℂ,E) 1 G.Points]
    [TopologicalSpace K] [ChartedSpace Z K] [IsManifold 𝓘(ℝ,Z) ∞ K] [CompactSpace K]

local notation "M" => Slot (ReductiveGroup.n G) → ℂ
local notation "JE" => 𝓘(ℝ,E)
local notation "JZ" => 𝓘(ℝ,Z)
local notation "JM" => 𝓘(ℝ,M)


theorem tangent_iff
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,M) G.coord)
    (hH : ContMDiff JZ JE ∞ (fun k : K => k.val))
    (hG : Function.Injective (D E M G.coord 1))
    (hi : Function.Injective (D Z E K.subtype 1))
    (u : M) :
    G.Tangent K u ↔ ∃ v ∈ LinearMap.range (D Z E K.subtype 1).toLinearMap,
      D E M G.coord 1 v = u := by
  let f := G.coord ∘ K.subtype
  have hf : ContMDiff JZ JM ∞ f := (real_smooth (E:=E) (D:=M) hcoord).comp hH
  have he : Topology.IsEmbedding f := (hf.continuous.isClosedEmbedding
    (G.coord_injective.comp Subtype.val_injective)).isEmbedding
  have hd := mfderiv_comp 1 (f := K.subtype) (g := G.coord)
    ((real_smooth (E:=E) (D:=M) hcoord).mdifferentiable (by simp) _) (hH.mdifferentiable (by simp) _)
  have ha (a : Z) : D Z M f 1 a = D E M G.coord 1 (D Z E K.subtype 1 a) :=
    DFunLike.congr_fun hd a
  have hinj : Function.Injective (D Z M f 1) := by
    intro a b h
    rw [ha,ha] at h
    exact hi (hG h)
  have h := exists_curve_iff_mem_range (v := u) (hf 1) hinj he
  constructor
  · rintro ⟨c,hc,hk,hd⟩
    obtain ⟨a,rfl⟩ := h.mp ⟨fun t => ⟨c t,hk t⟩,Subtype.ext hc,hd⟩
    exact ⟨_,⟨a,rfl⟩,(ha a).symm⟩
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    obtain ⟨c,hc,hd⟩ := h.mpr ⟨a,ha a⟩
    exact ⟨fun t => (c t).val,congrArg Subtype.val hc,fun t => (c t).property,hd⟩

theorem of_compact_real_form
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,M) G.coord)
    (hH : ContMDiff JZ JE ∞ (fun k : K => k.val))
    (hG : Function.Injective (D E M G.coord 1))
    (hi : Function.Injective (D Z E K.subtype 1))
    (hr : G.CompactRealForm K) :
    CompactConjugation (LinearMap.range (D Z E K.subtype 1).toLinearMap) := by
  let d : E →ₗ[ℂ] M := {
    toFun := D E M G.coord 1
    map_add' := map_add _
    map_smul' := by
      intro c v
      have he : D E M G.coord 1 (Complex.I • v) = Complex.I • D E M G.coord 1 v :=
        (complex_iff (1 : G.Points) ((real_smooth (E:=E) (D:=M) hcoord).mdifferentiable (by simp) _)).mp (hcoord _) v
      rw [RingHom.id_apply,complex_smul_split c v,complex_smul_split c (D E M G.coord 1 v),
        map_add,map_smul,map_smul,he] }
  refine of_coordinates d hG (G.Tangent K) (tangent_iff hcoord hH hG hi) ?_ hr.2.2
  intro u
  obtain ⟨c,hc,hd⟩ := exists_curve_of_deriv ((real_smooth (E:=E) (D:=M) hcoord).mdifferentiable (by simp) (1 : G.Points)) u
  exact (hr.2.1 _).mp ⟨c,hc,fun _ => Set.mem_univ _,hd⟩

end CompactConjugation
end NonlinearBKNMorphism.Graphs.Hamiltonian
