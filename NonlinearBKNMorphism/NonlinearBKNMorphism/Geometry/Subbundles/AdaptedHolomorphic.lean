import NonlinearBKNMorphism.Geometry.Subbundles.HolomorphicGauge
import NonlinearBKNMorphism.Geometry.Subbundles.OperatorStability

/-!
# Holomorphic frames for a subbundle

An adapted holomorphic vector frame takes the given subbundle to the
fixed coordinate subspace. Its derivative preserves that subspace on
overlaps. Differentiating the frame equation shows that the projected
connection has the same holomorphic frames after restriction.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations Subbundles.Projective537
open Graphs.ComplexCoordinates Sections

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance adaptedHolBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance adaptedHolRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "X₀" => B × Model m
local notation "W₀" => Model m
local notation "δ" => Coupling.Global.D
local notation "Fr" => Ambient m ≃ₗᵢ[ℂ] E

set_option maxHeartbeats 850000



local notation "EndE" => E →L[ℂ] E

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    (j : G →ₗᵢ[ℂ] E) {k : ℕ} {s : S} {i : ι} {g : S → E →L[ℂ] E}

/-- An ordinary adapted frame, with the holomorphicity equation written
in the given unitary coordinates. -/
def AdaptedFrames (L : D.frames.Connection) : Prop :=
  ∀ s : S, ∃ g : S → EndE, g s = ContinuousLinearMap.id ℂ E ∧
    ∀ᶠ t in 𝓝 s, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g t ∧
      D.GaugeComplex L (D.frames.indexAt s) g t ∧
      ∀ z, g t z ∈ Set.range j ↔ z ∈ Set.range j

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
private theorem retraction (z : E) (hz : z ∈ Set.range j) :
    j (j.toContinuousLinearMap.adjoint z) = z := by
  obtain ⟨v,rfl⟩ := hz
  apply congrArg j
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact j.inner_map_map w v

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
private theorem derivative_preserves
    (dg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g s)
    (hf : ∀ᶠ t in 𝓝 s, ∀ z, g t z ∈ Set.range j ↔ z ∈ Set.range j) (v : B) :
    Stable j (realD B EndE g s v) := by
  intro u
  let J := j.toContinuousLinearMap
  let e := (ContinuousLinearMap.apply ℂ E (j u)).restrictScalars ℝ
  let T : EndE →L[ℝ] E :=
    ((J.comp J.adjoint - ContinuousLinearMap.id ℂ E).restrictScalars ℝ).comp e
  have he : T ∘ g =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [hf] with y hy
    exact sub_eq_zero.mpr (retraction j _ ((hy _).mpr ⟨u,rfl⟩))
  have hd := realD_congr (D := B) (A := E) he
  rw [realD_comp s T.differentiableAt.mdifferentiableAt (dg.mdifferentiableAt (by simp)),
    realD_model,T.fderiv] at hd
  have hh : realD B E (fun _ : S => (0 : E)) s = 0 := mfderiv_const
  rw [hh] at hd
  exact ⟨J.adjoint (realD B EndE g s v (j u)),sub_eq_zero.mp (DFunLike.congr_fun hd v)⟩

variable {D j} {L : D.frames.Connection}

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem gauge_preserves
    (hc : D.GaugeComplex L i g s)
    (dg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g s)
    (hf : ∀ᶠ t in 𝓝 s, ∀ z, g t z ∈ Set.range j ↔ z ∈ Set.range j) (v : B) (w : G) :
    L.form i s (Complex.I • v) (j w) - Complex.I • L.form i s v (j w) ∈ Set.range j := by
  obtain ⟨u,hu⟩ := derivative_preserves j dg hf (Complex.I • v) w
  obtain ⟨t,ht⟩ := derivative_preserves j dg hf v w
  apply (hf.self_of_nhds _).mp
  refine ⟨u - Complex.I • t,?_⟩
  rw [map_sub,map_smul,hu,ht,map_sub (g s),map_smul (g s)]
  have he := hc v (j w)
  rw [smul_sub] at he
  exact sub_eq_sub_iff_sub_eq_sub.mp he

variable (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)

private theorem gauge_compressed
    (hc : D.GaugeComplex L i g s)
    (dg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g s)
    (hf : ∀ᶠ t in 𝓝 s, ∀ z, g t z ∈ Set.range j ↔ z ∈ Set.range j) :
    (h.data hk).GaugeComplex (h.connection L) i (compress j ∘ g) s := by
  let q := j.toContinuousLinearMap.adjoint
  have hd : δ B (G →L[ℂ] G) (compress j ∘ g) s = (compress j).comp (δ B EndE g s) := by
    have he := realD_comp s (compress j).differentiableAt.mdifferentiableAt
      (dg.mdifferentiableAt (by simp))
    rw [realD_model,(compress j).fderiv] at he
    exact he
  intro v w
  rw [hd]
  let U := L.form i s (Complex.I • v) (j w)
  let V := L.form i s v (j w)
  have hh : j (q (U - Complex.I • V)) = U - Complex.I • V :=
    retraction j _ (gauge_preserves hc dg hf v w)
  have hg := congrArg q (hc v (j w))
  change q (_ - g s U) = q (Complex.I • (_ - g s V)) at hg
  rw [map_sub q,map_smul q,map_sub q,smul_sub] at hg
  have hm := sub_eq_sub_iff_sub_eq_sub.mp hg
  rw [← map_smul q _ (g s V),← map_sub q (g s U),← map_smul (g s),← map_sub (g s)] at hm
  rw [← hh,map_sub q U,map_smul q,map_sub j,map_smul j,map_sub (g s),map_smul (g s),
    map_sub q (g s _),map_smul q] at hm
  rw [smul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mpr hm

namespace AdaptedFrames

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem ambient (f : D.AdaptedFrames j L) : D.HolomorphicFrames L := by
  intro s
  obtain ⟨g,hg,ht⟩ := f s
  exact ⟨g,hg,ht.mono fun _ hy => ⟨hy.1,hy.2.1⟩⟩

theorem subbundle (f : D.AdaptedFrames j L) :
    (h.data hk).HolomorphicFrames (h.connection L) := by
  intro s
  obtain ⟨g,hg,ht⟩ := f s
  refine ⟨compress j ∘ g,?_,?_⟩
  · rw [Function.comp_apply,hg]
    apply ContinuousLinearMap.ext
    intro v
    apply j.injective
    exact retraction j (j v) ⟨v,rfl⟩
  · filter_upwards [eventually_eventually_nhds.mpr ht] with y hy
    exact ⟨(compress j).contDiff.contDiffAt.contMDiffAt.comp y hy.self_of_nhds.1,
      gauge_compressed h hk hy.self_of_nhds.2.1 hy.self_of_nhds.1 (hy.mono fun _ h' => h'.2.2)⟩

end AdaptedFrames
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
