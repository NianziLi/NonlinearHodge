import NonlinearBKNMorphism.Geometry.Subbundles.AdaptedHolomorphic
import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorChern

/-!
# Chern connections in adapted holomorphic and unitary frames

Start with a Chern connection in a holomorphic vector atlas and its
expression in an adapted unitary atlas. A fixed coordinate subspace
in a holomorphic frame can be different from the one in the unitary
frame. Normalization at a single point identifies the two, and the
ordinary connection transformation gives the local frame equation
used to build the complex projectivizations.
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

local instance chernEntryBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance chernEntryRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "X₀" => B × Model m
local notation "W₀" => Model m
local notation "δ" => Coupling.Global.D
local notation "Fr" => Ambient m ≃ₗᵢ[ℂ] E

set_option maxHeartbeats 850000

local notation "EndE" => E →L[ℂ] E
variable {κ : Type*} {A : Atlas B S E κ} {T : A.Connection} {H : A.Hermitian}
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (j : G →ₗᵢ[ℂ] E) (L : D.frames.Connection)

/-- In the holomorphic chart b, the transformation g from the chosen
unitary chart takes the given subbundle to a fixed linear subspace.
The connection transformation is the standard inhomogeneous law. -/
def RepresentsChern (T : A.Connection) : Prop :=
  ∀ s : S, ∃ (b : κ) (g : S → EndE) (W : Submodule ℂ E),
    Function.Bijective (g s) ∧ ∀ᶠ t in 𝓝 s, t ∈ A.baseSet b ∧
      ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g t ∧
      (∀ z, g t z ∈ W ↔ z ∈ Set.range j) ∧
      ∀ v, (T.form b t v).comp (g t) =
        (g t).comp (L.form (D.frames.indexAt s) t v) - δ B EndE g t v

variable {D j L} {s : S} {b : κ} {i : ι} {g : S → E →L[ℂ] E}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem chern_complex (hT : T.Chern H) (hb : s ∈ A.baseSet b) (v : B) :
    T.form b s (Complex.I • v) = Complex.I • T.form b s v := by
  have he := hT.bar b s hb (Complex.I • v)
  change (2 : ℂ)⁻¹ • (inBase T.form b s (chartAt B s s) (Complex.I • v) +
    Complex.I • inBase T.form b s (chartAt B s s) (Complex.I • Complex.I • v)) = 0 at he
  rw [inBase_center,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,smul_neg,
    ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (by norm_num))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem gaugeComplex_of_chern (hT : T.Chern H) (hb : s ∈ A.baseSet b)
    (he : ∀ v, (T.form b s v).comp (g s) = (g s).comp (L.form i s v) - δ B EndE g s v) :
    D.GaugeComplex L i g s := by
  intro v z
  have hd (u : B) : δ B EndE g s u z - g s (L.form i s u z) = -(T.form b s u (g s z)) := by
    have hh : T.form b s u (g s z) = g s (L.form i s u z) - δ B EndE g s u z :=
      DFunLike.congr_fun (he u) z
    rw [hh,neg_sub]
  rw [hd,hd,chern_complex hT hb,smul_apply,smul_neg]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem GaugeComplex.post (hc : D.GaugeComplex L i g s)
    (hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g s) (N : EndE) :
    D.GaugeComplex L i (fun t => N.comp (g t)) s := by
  let U := (ContinuousLinearMap.compL ℂ E E E N).restrictScalars ℝ
  have hd : δ B EndE (fun t => N.comp (g t)) s = U.comp (δ B EndE g s) := by
    have he := realD_comp s U.differentiableAt.mdifferentiableAt (hg.mdifferentiableAt (by simp))
    rw [realD_model,U.fderiv] at he
    exact he
  intro v z
  rw [hd]
  have hh := congrArg N (hc v z)
  rw [map_sub N,map_smul N,map_sub N] at hh
  exact hh

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem RepresentsChern.adapted (r : D.RepresentsChern j L T) (hT : T.Chern H) :
    D.AdaptedFrames j L := by
  intro s
  obtain ⟨b,g,W,hg,h⟩ := r s
  let e := (LinearEquiv.ofBijective (g s).toLinearMap hg).toContinuousLinearEquiv
  let N := e.symm.toContinuousLinearMap
  refine ⟨fun t => N.comp (g t),ContinuousLinearMap.ext (fun z => e.symm_apply_apply z),?_⟩
  filter_upwards [h] with t ht
  let U := (ContinuousLinearMap.compL ℂ E E E N).restrictScalars ℝ
  refine ⟨(U.contDiff.contDiffAt.contMDiffAt.comp t ht.2.1),
    (gaugeComplex_of_chern (D := D) (L := L) (i := D.frames.indexAt s) (g := g)
      hT ht.1 ht.2.2.2).post ht.2.1 N,fun z => ?_⟩
  have h₀ := h.self_of_nhds.2.2.1 (e.symm (g t z))
  have he : g s (e.symm (g t z)) = g t z := e.apply_symm_apply _
  rw [he] at h₀
  exact h₀.symm.trans (ht.2.2.1 z)

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
