import ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameCompact
import ComplexFiberBundle.Geometry.HodgeVariation.ChernEquations
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsScalarEquivalence
import ComplexFiberBundle.Geometry.HodgeVariation.ChernAdjointSplit
import ComplexFiberBundle.Geometry.HodgeVariation.ChernVertical

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}

local notation "Λ" => LieCharts.ofComplex e L
local notation "H₀" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)
variable {Q E S ι κ α F : Type*}
    [TopologicalSpace Q] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F]
    {A : Atlas Q E S G ι} {D : Charts S (Fin 2 → ℝ) α}
    {j : CurveAtlas S κ} {u : FixedTensor ι E (Coord d)} {R : Set Q}
    {i : κ} {z : ℂ}

/-- Compute the right velocity at a horizontal lift through the chosen compact frame. -/
theorem horizontal_centered_velocity (U : FramedAtlas A j H₀ u) (pr : Principal A D H₀)
    (hg : ComplexSemisimple H₀ 1) (hu : fixedPair A H₀ 1 F u)
    (hj : CurveCompatible j D) (σ : Cartan L K) (hR : Reduction A K R)
    {c : κ → ℂ → G}
    (hc : ∀ i z, z ∈ (j.e i).target → A.R (c i z) (U.σ i z) ∈ R ∧ ProductChart.Into H₀ (c i) z)
    {i : κ} {z : ℂ} (hz : z ∈ (j.e i).target)
    (dag : Coord (Λ).dim ≃ₛₗ[starRingEnd ℂ] Coord (Λ).dim)
    (hdag : ∀ v, dag v = adjointAt H₀ 1 (c i z) (σ.adjoint (adjointAt H₀ 1 (c i z)⁻¹ v)))
    {β : ℝ → Q} {a : ℂ}
    (hh : Horizontal A (rescale higgsFactor u) R H₀ 1 σ.adjoint (A.R (c i z) (U.σ i z)) β)
    (hβ : HasDerivAt (fun t => j.e i (A.π (β t))) a 0) :
    let q := higgsFactor • U.φ i z
    let B := -rightOne H₀ 1 (c i) z - dag (rightBar H₀ 1 (c i) z)
    ContinuousAt (U.ratio pr i ∘ β) 0 ∧
    HasDerivAt (fun t => (H₀).c 1 (U.ratio pr i (β t) * (c i z)⁻¹))
      (-a • (B + q) - conj a • dag q) 0 := by
  intro q B
  let b := c i z
  let p := A.R b (U.σ i z)
  obtain ⟨l,hl,w,v,hw,hv,hC⟩ := hh
  obtain ⟨T₀,hT,hTensor⟩ := frame_centered_speed U pr hg hu hj hz (g:=b) hl
  let T : E →L[ℝ] ℂ × Coord (Λ).dim := T₀
  have hπ : A.π (β 0) ∈ (j.e i).source := by
    rw [hw.1,← (A.fibers (U.σ i z) p).mpr ⟨b,rfl⟩,(U.frame i _ hz).1.2.1]
    exact (j.e i).map_target hz
  refine ⟨(U.ratio_continuous pr i _ hπ).comp hw.2.1,?_⟩
  have hx : (T w).1 = a := (hT β w hw).1.unique hβ
  let x : Coord (Λ).dim := higgsFactor • (u.Φ l (A.c l p) w)
  let y : Coord (Λ).dim := x + (show Coord (Λ).dim from σ.adjoint x)
  have ho := orbit_frame_velocity U pr hg hz b y
  obtain ⟨ho₁,ho₂⟩ := hT (orbit A H₀ 1 p y) v hv
  have hv₁ : (T v).1 = 0 := ho₁.unique ho.1
  have hv₂ : (T v).2 = adjointAt H₀ 1 b y := ho₂.unique ho.2
  have hsk (w' : E) (hh : InReduction A R l p w') :
      dag ((T w').2 - rightVelocity H₀ 1 (c i) z (T w').1) =
        -((T w').2 - rightVelocity H₀ 1 (c i) z (T w').1) := by
    obtain ⟨ρ,hρ,hr⟩ := hh
    exact compact_velocity U pr hg σ hR (fun s hs => (hc i s hs).1) (hc i z hz).2 hz
      dag hdag ρ hρ.1 hρ.2.1 hr (hT _ _ hρ).1 (hT _ _ hρ).2
  have h₁ := hsk (w+v) hC.1
  have h₂ := hsk (u.J l (A.c l p) (w+v)) hC.2
  have hrot : T (u.J l (A.c l p) (w+v)) = Complex.I • T (w+v) := (hTensor _).1
  rw [hrot] at h₂
  have ht := chern_skew_equations H₀ 1 (c i) z (T (w+v)).1 dag (T (w+v)).2 h₁ h₂
  have hm : (T (w+v)).1 = a := by rw [map_add,Prod.fst_add,hx,hv₁,add_zero]
  rw [hm,map_add,Prod.snd_add,hv₂] at ht
  have hxx : x = adjointAt H₀ 1 b⁻¹ (a • q) := by
    have hx₀ : x = higgsFactor • ((T w).1 • adjointAt H₀ 1 b⁻¹ (U.φ i z)) :=
      congrArg (fun r : Coord (Λ).dim => higgsFactor • r) (hTensor w).2
    rw [hx₀,hx]
    exact (smul_comm higgsFactor a _).trans ((congrArg (a • ·)
      (map_smul (hg.adjointEquiv b⁻¹) higgsFactor (U.φ i z)).symm).trans
        (map_smul (hg.adjointEquiv b⁻¹) a _).symm)
  have hy : adjointAt H₀ 1 b y = a • q + conj a • dag q := by
    unfold y
    rw [hxx]
    exact adjoint_split hg b σ.adjoint dag hdag a q
  rw [hy] at ht
  have hd : (T w).2 = -a • (B + q) - conj a • dag q := by
    rw [eq_sub_of_add_eq ht]
    dsimp only [B]
    rw [neg_smul,smul_add,smul_add,smul_sub,smul_neg]
    abel
  rw [← hd]
  exact (hT β w hw).2

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
