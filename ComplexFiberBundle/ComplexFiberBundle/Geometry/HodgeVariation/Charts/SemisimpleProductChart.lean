import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleCompatiblePatch

/-! # Linear product coordinates in a smooth local marking

Composing the marking with a fixed base chart gives a chart in a real
normed space. Its first differential is the complex linear base coordinate
change after projection, while its second differential is the Betti velocity.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalMarking

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

attribute [local instance] Submersion.underlyingRealManifold

universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (M : LocalMarking D V)
  {x y : D.total.carrier}

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,S.model × V)
local notation "JB" => 𝓘(ℂ,S.model)

/-- The base chart is centered at the projection of the chosen point. -/
def productChart (x : D.total.carrier) : OpenPartialHomeomorph D.total.carrier (S.model × V) :=
  M.chart.trans ((chartAt S.model (D.projection x)).prod (OpenPartialHomeomorph.refl V))

theorem productChart_mem (hx : x ∈ M.chart.source) : x ∈ (M.productChart x).source := by
  refine ⟨hx, ?_, Set.mem_univ _⟩
  change (M.chart x).1 ∈ (chartAt S.model (D.projection x)).source
  rw [M.over _ hx]
  exact mem_chart_source _ _

theorem productChart_base_mem (hy : y ∈ (M.productChart x).source) :
    D.projection y ∈ (chartAt S.model (D.projection x)).source := by
  rw [← M.over y hy.1]
  exact hy.2.1

theorem productChart_apply (hy : y ∈ (M.productChart x).source) :
    M.productChart x y =
      (chartAt S.model (D.projection x) (D.projection y),M.betti y) := by
  rw [← M.over y hy.1]
  rfl

theorem productChart_smooth (hy : y ∈ (M.productChart x).source) :
    ContMDiffAt IX IP ∞ (M.productChart x) y := by
  have hd : ContMDiffAt IB IB ∞ (chartAt S.model (D.projection x)) (M.chart y).1 :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hy.2.1
  exact (hd.comp y (contMDiffAt_fst.comp y (M.forward y hy.1))).prodMk_space (M.betti_smooth hy.1)

theorem productChart_inverse {z : S.model × V} (hz : z ∈ (M.productChart x).target) :
    ContMDiffAt IP IX ∞ (M.productChart x).symm z := by
  let e := chartAt S.model (D.projection x)
  have hd : ContMDiffAt IB IB ∞ e.symm z.1 :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hz.1.1
  have hf : ContMDiffAt IP IB ∞ Prod.fst z := contDiffAt_fst.contMDiffAt
  have hs : ContMDiffAt IP IV ∞ Prod.snd z := contDiffAt_snd.contMDiffAt
  have hh : ContMDiffAt IP (ModelWithCorners.prod IB IV) ∞ (fun t => (e.symm t.1,t.2)) z :=
    (hd.comp z hf).prodMk hs
  exact (M.inverse (e.symm z.1,z.2) hz.2).comp (f := fun t : S.model × V => (e.symm t.1,t.2)) z hh

/-- The two components of a tangent vector in the fixed product coordinates. -/
theorem productChart_deriv (hy : y ∈ (M.productChart x).source) (w : D.total.model) :
    mfderiv IX IP (M.productChart x) y w =
      (mfderiv IB IB (chartAt S.model (D.projection x)) (D.projection y)
        (TangentSequence.projection (E := D.total.model) (B := S.model) D.projection y w),
        mfderiv IX IV M.betti y w) := by
  let e := chartAt S.model (D.projection x)
  have he : Prod.fst ∘ M.productChart x =ᶠ[𝓝 y] e ∘ D.projection := by
    filter_upwards [(M.productChart x).open_source.mem_nhds hy] with t ht
    exact congrArg Prod.fst (M.productChart_apply ht)
  have hp := (M.productChart_smooth hy).mdifferentiableAt (by simp)
  have hf := mfderiv_comp_apply y differentiableAt_fst.mdifferentiableAt hp w
  have hs := mfderiv_comp_apply y differentiableAt_snd.mdifferentiableAt hp w
  rw [he.mfderiv_eq (I := IX) (I' := IB), mfderiv_eq_fderiv, fderiv_fst] at hf
  rw [mfderiv_eq_fderiv, fderiv_snd] at hs
  have hd := ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic y)
  have hb := mfderiv_comp_apply y
    ((mdifferentiable_chart (I := IB) (D.projection x)).mdifferentiableAt (M.productChart_base_mem hy))
    hd.mdifferentiableAt w
  rw [hd.mfderiv] at hb
  exact Prod.ext (hf.symm.trans hb) hs.symm

/-- The real base coordinate differential commutes with the complex structure. -/
theorem product_base_complex (hy : y ∈ (M.productChart x).source) (b : S.model) :
    mfderiv IB IB (chartAt S.model (D.projection x)) (D.projection y) (Complex.I • b) =
      Complex.I • (show S.model from
        mfderiv IB IB (chartAt S.model (D.projection x)) (D.projection y) b) := by
  have hd := (mdifferentiable_chart (I := JB) (D.projection x)).mdifferentiableAt
    (M.productChart_base_mem hy)
  rw [(ChernConnection.mfderiv_real_of_holomorphic hd).mfderiv]
  exact map_smul (show S.model →L[ℂ] S.model from
    mfderiv JB JB (chartAt S.model (D.projection x)) (D.projection y)) Complex.I b

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalMarking
