import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleMarkingSmooth

/-! # Smooth vertical tangent vectors in Betti coordinates

On the kernel of the tangent projection, the Betti component alone
detects smoothness along an arbitrary smooth family of points.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalMarking

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2200000

universe u

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : LocalMarking D V)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IB IV)
local notation "TB" => (ModelWithCorners.tangent IB)
local notation "TV" => (ModelWithCorners.tangent IV)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TP" => (ModelWithCorners.tangent IP)

variable [IsManifold 𝓘(ℝ,D.total.model) ∞ D.total.carrier]
  {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace P] [ChartedSpace H P] {p : P} {f : P → D.total.carrier}
  {w : ∀ t, TangentSpace 𝓘(ℝ,D.total.model) (f t)}

/-- The differential of the Betti coordinate sends smooth tangent
families to smooth vector-valued functions. -/
theorem betti_derivative_smooth (hx : f p ∈ M.chart.source)
    (hw : ContMDiffAt I TX ∞ (fun t => (⟨f t,w t⟩ : TangentBundle IX D.total.carrier)) p) :
    ContMDiffAt I IV ∞ (fun t => mfderiv IX IV M.betti (f t) (w t)) p := by
  let W : P → TangentBundle IX D.total.carrier := fun t => ⟨f t,w t⟩
  let T := tangentMapWithin IX IV M.betti M.chart.source
  have hb : ContMDiffOn IX IV ∞ M.betti M.chart.source :=
    fun _ hy => (M.betti_smooth hy).contMDiffWithinAt
  have op : IsOpen (Bundle.TotalSpace.proj ⁻¹' M.chart.source : Set (TangentBundle IX _)) :=
    M.chart.open_source.preimage (FiberBundle.continuous_proj _ _)
  have mem : W p ∈ (Bundle.TotalSpace.proj ⁻¹' M.chart.source : Set (TangentBundle IX _)) := hx
  have hT : ContMDiffAt TX TV ∞ T (W p) :=
    (hb.contMDiffOn_tangentMapWithin (by simp) M.chart.open_source.uniqueMDiffOn).contMDiffAt
      (op.mem_nhds mem)
  have hsecond : ContMDiff TV IV ∞ (fun v : TangentBundle IV V => v.2) :=
    contMDiff_snd_tangentBundle_modelSpace V IV
  apply (hsecond.contMDiffAt.comp p (hT.comp p hw)).congr_of_eventuallyEq
  filter_upwards [hw.continuousAt.eventually_mem (op.mem_nhds mem)] with t ht
  change mfderiv IX IV M.betti (f t) (w t) = mfderivWithin IX IV M.betti M.chart.source (f t) (w t)
  rw [mfderivWithin_of_mem_nhds (M.chart.open_source.mem_nhds ht)]

variable [IsManifold 𝓘(ℝ,S.model) ∞ S.carrier]

/-- A vertical tangent family over a smooth map is smooth whenever its
Betti component is smooth. -/
theorem vertical_smooth (hx : f p ∈ M.chart.source) (hf : ContMDiffAt I IX ∞ f p)
    (hv : ∀ᶠ t in 𝓝 p, mfderiv IX IB D.projection (f t) (w t) = 0)
    (hd : ContMDiffAt I IV ∞ (fun t => mfderiv IX IV M.betti (f t) (w t)) p) :
    ContMDiffAt I TX ∞ (fun t => (⟨f t,w t⟩ : TangentBundle IX D.total.carrier)) p := by
  let dw : P → V := fun t => mfderiv IX IV M.betti (f t) (w t)
  let swap := (equivTangentBundleProd IB S.carrier IV V).symm
  let W : P → TangentBundle IP (S.carrier × V) :=
    fun t => swap (⟨(M.chart (f t)).1,0⟩, ⟨M.betti (f t),dw t⟩)
  let T := tangentMapWithin IP IX M.chart.symm M.chart.target
  have hzero : ContMDiffAt I TB ∞
      (fun t => (⟨(M.chart (f t)).1,0⟩ : TangentBundle IB S.carrier)) p :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace IB : S.carrier → Type _) _).comp p
      (contMDiffAt_fst.comp p ((M.forward _ hx).comp p hf))
  have hV : ContMDiffAt I TV ∞
      (fun t => (⟨M.betti (f t),dw t⟩ : TangentBundle IV V)) p := by
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    refine ⟨(M.betti_smooth hx).comp p hf, ?_⟩
    simpa [dw] using hd
  have hW : ContMDiffAt I TP ∞ W p :=
    (contMDiff_equivTangentBundleProd_symm (n := ∞)).contMDiffAt.comp p (hzero.prodMk hV)
  have hi : ContMDiffOn IP IX ∞ M.chart.symm M.chart.target :=
    fun z hz => (M.inverse z hz).contMDiffWithinAt
  have op : IsOpen (Bundle.TotalSpace.proj ⁻¹' M.chart.target : Set (TangentBundle IP _)) :=
    M.chart.open_target.preimage (FiberBundle.continuous_proj _ _)
  have mem : W p ∈ (Bundle.TotalSpace.proj ⁻¹' M.chart.target : Set (TangentBundle IP _)) :=
    M.chart.map_source hx
  have hT : ContMDiffAt TP TX ∞ T (W p) :=
    (hi.contMDiffOn_tangentMapWithin (by simp) M.chart.open_target.uniqueMDiffOn).contMDiffAt
      (op.mem_nhds mem)
  apply (hT.comp p hW).congr_of_eventuallyEq
  filter_upwards [hv,hf.continuousAt.eventually_mem (M.chart.open_source.mem_nhds hx)] with t ht hs
  refine Bundle.TotalSpace.ext (M.chart.left_inv hs).symm (heq_of_eq ?_)
  change w t = mfderivWithin IP IX M.chart.symm M.chart.target (M.chart (f t)) (0,dw t)
  have hc : mfderiv IX IP M.chart (f t) (w t) = (0,dw t) := by
    erw [M.derivative_coordinates hs, ht]
    rfl
  have eq : M.chart.symm ∘ M.chart =ᶠ[𝓝 (f t)] id := M.chart.eventually_left_inverse hs
  have hd₁ := (M.forward _ hs).mdifferentiableAt (by simp)
  have hd₂ := (M.inverse _ (M.chart.map_source hs)).mdifferentiableAt (by simp)
  rw [mfderivWithin_of_mem_nhds (M.chart.open_target.mem_nhds (M.chart.map_source hs)), ← hc,
    ← mfderiv_comp_apply (f t) hd₂ hd₁, eq.mfderiv_eq (I := IX) (I' := IX), mfderiv_id]
  rfl

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalMarking
