import NonlinearBKNMorphism.Geometry.Correspondence.GroupMaurer
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity

/-!
# Local integration of the Lie algebra valued Dolbeault equation

Project the integrability identity through the faithful representation,
solve the resulting matrix system, then retract the resulting frame to
the given group. Its right logarithmic derivative is measured in the
exponential chart at the identity of that group.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism NonlinearBKNMorphism.Dolbeault NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.ClassicalBundles.Principal Filter Set
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate

variable (G : ReductiveGroup)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Smooth antilinear coefficients satisfying the right Maurer–Cartan equation. -/
structure LieFlatAt (A : E → E → G.Lie) (x : E) : Prop where
  smooth : ∀ v, ContDiffAt ℝ ∞ (fun y => A y v) x
  add : ∀ u v, A x (u+v) = A x u + A x v
  smul : ∀ (c : ℂ) v, A x (c • v) = conj c • A x v
  flat : ∀ u v, barD (fun y => A y v) x u - barD (fun y => A y u) x v =
    bracket G.expFrame (A x u) (A x v)

variable {A : E → E → G.Lie} {x : E}

theorem matrix_flat (h : G.LieFlatAt A x) :
    FlatAt (fun p v => G.lieRep (A p v)) x := by
  refine ⟨fun v => (G.lieRep.contDiff.restrict_scalars ℝ).contDiffAt.comp x (h.smooth v),
    fun u v => ?_,fun c v => ?_,fun u v => ?_⟩
  · rw [h.add,map_add]
  · rw [h.smul,map_smul]
  · have hp (w z : E) :
        barD (fun y => G.lieRep (A y w)) x z = G.lieRep (barD (fun y => A y w) x z) := by
      have h₁ := barD_holomorphic_comp (g := G.lieRep) G.lieRep.differentiableAt
        ((h.smooth w).differentiableAt (by simp)) z
      exact h₁.trans (DFunLike.congr_fun
        (G.lieRep.hasFDerivAt (x := A x w)).fderiv (barD (fun y => A y w) x z))
    rw [hp,hp,← map_sub,h.flat,G.lieRep_bracket]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem group_slice_smooth {r : Square G.n → G.Lie} {U : E → Square G.n}
    (hr : ContDiffAt ℂ ω r (U x)) (hU : ContDiffAt ℝ ∞ U x) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,G.Lie) ∞ (fun p => G.matrixExp (r (U p))) x := by
  have h₁ : ContMDiff 𝓘(ℝ,G.Lie) 𝓘(ℝ,G.Lie) ∞ G.matrixExp :=
    Subfibrations.smooth_of_complex (Subfibrations.holomorphic_smooth G.matrixExp_holomorphic)
  have h₂ : ContDiffAt ℝ ∞ (r ∘ U) x := by
    exact ((hr.of_le (by simp : (∞ : WithTop ℕ∞) ≤ ω)).restrict_scalars ℝ).comp x hU
  exact (h₁ _).comp x (contMDiffAt_iff_contDiffAt.mpr h₂)

/-- Integrate a flat Lie algebra valued antilinear form near its base point.
The frame equals the identity at that point. The ambient equation and the
right logarithmic derivative hold throughout the same open neighborhood. -/
theorem group_koszul_malgrange [FiniteDimensional ℂ E] (h : ∀ᶠ y in 𝓝 x, G.LieFlatAt A y) :
    ∃ (g : E → G.MatrixCarrier) (V : Set E), g x = 1 ∧ IsOpen V ∧ x ∈ V ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,G.Lie) ∞ g V ∧
      (∀ p ∈ V, ∀ v, barD (G.embed ∘ g) p v =
        G.ambientMul (A p v).val (G.embed (g p))) ∧
      ∀ p ∈ V, ∀ v, barD (fun y => G.matrixChart 1 (g y * (g p)⁻¹)) p v = A p v := by
  obtain ⟨r,h₁,hr⟩ := G.group_slice
  obtain ⟨U,S,hU,ho,hx,hs,_,hsol⟩ :=
    koszul_malgrange (h.mono fun _ hy => G.matrix_flat hy)
  rw [← hU] at hr
  have hc : ContinuousAt U x := (hs.contDiffAt (ho.mem_nhds hx)).continuousAt
  obtain ⟨V,hV,hVo,hVx⟩ := mem_nhds_iff.mp
    ((ho.eventually_mem hx).and (hc.eventually hr))
  let g := fun y => G.matrixExp (r (U y))
  have h₀ : g x = 1 := by simp [g,hU,h₁,G.matrixExp_zero]
  refine ⟨g,V,h₀,hVo,hVx,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hpS,hrp,_⟩ := hV hp
    exact (G.group_slice_smooth hrp (hs.contDiffAt (ho.mem_nhds hpS))).contMDiffWithinAt
  · intro p hp v
    obtain ⟨hpS,hrp,hep⟩ := hV hp
    have hU' := (hs.contDiffAt (ho.mem_nhds hpS)).differentiableAt (by simp)
    have hd := hrp.differentiableAt (by simp)
    have he := barD_holomorphic_comp ((G.ambientExp_diff _).comp (U p) hd) hU' v
    rw [hsol p hpS v] at he
    exact he.trans (G.group_slice_ambient hd hep (A p v))
  · intro p hp v
    obtain ⟨hpS,hrp,hep⟩ := hV hp
    have hU' := (hs.contDiffAt (ho.mem_nhds hpS)).differentiableAt (by simp)
    have hd := hrp.differentiableAt (by simp)
    have he := barD_holomorphic_comp (G.group_slice_log_diff hd) hU' v
    rw [hsol p hpS v] at he
    exact he.trans (G.group_slice_log hd hep (A p v))

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
