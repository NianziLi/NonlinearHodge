import NonlinearBKNMorphism.Algebra.LieTheory.HolomorphicActionCharts
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Differentiating a holomorphic action into the actual tangent bundle -/

noncomputable section
open Set Topology Bundle
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.AssociatedHiggs

universe u
variable {S G Y : ComplexManifold.{u}}
variable {E M H : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M]
variable {D N : Type u} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℂ,D) ⊤ N]
local notation "IN" => 𝓘(ℂ,D)
local notation "TN" => ModelWithCorners.tangent IN

local notation "IS" => 𝓘(ℂ,S.model)
local notation "IG" => 𝓘(ℂ,G.model)
local notation "IY" => 𝓘(ℂ,Y.model)
local notation "INY" => ModelWithCorners.prod IN IY
local notation "IGY" => ModelWithCorners.prod IG IY
local notation "ISY" => ModelWithCorners.prod IS IY
local notation "TY" => ModelWithCorners.tangent IY
local notation "TG" => ModelWithCorners.tangent IG

private theorem fixedTangentFiber (g : N) :
    ContMDiff IN TN ⊤ (fun t : D => (⟨g,t⟩ : TangentBundle IN N)) := by
  intro t
  apply contMDiffAt_totalSpace_iff.mpr
  refine ⟨contMDiffAt_const,?_⟩
  have h (z : D) :
      (trivializationAt D (TangentSpace IN) g (⟨g,z⟩ : TangentBundle IN N)).2 = z := by
    change tangentCoordChange IN g g g z = z
    exact tangentCoordChange_self (mem_extChartAt_source (I := IN) g)
  simpa only [h] using! (contMDiffAt_id : ContMDiffAt IN IN ⊤ (id : D → D) t)

/-- Differentiating in an orbit parameter only requires a holomorphic
joint orbit map near the identity parameter and the point under consideration. -/
theorem orbit_section_holomorphicAt
    (k : N × Y.carrier → Y.carrier) (e : N) (U : Set (N × Y.carrier))
    (hU : IsOpen U) (hk : ContMDiffOn INY IY ⊤ k U)
    (z : M → Y.carrier) (a : M → D) (p : M)
    (hz : MDifferentiableAt I IY z p) (ha : MDifferentiableAt I IN a p)
    (hp : (e,z p) ∈ U) (he : (fun q => k (e,z q)) =ᶠ[𝓝 p] z) :
    MDifferentiableAt I TY (fun q => (⟨z q,
      mfderiv IN IY (fun g : N => k (g,z q)) e (a q)⟩ : TangentBundle IY Y.carrier)) p := by
  let V := fun q : M =>
    ((⟨e,a q⟩ : TangentBundle IN N),(⟨z q,0⟩ : TangentBundle IY Y.carrier))
  let swap := (equivTangentBundleProd IN N IY Y.carrier).symm
  have left : MDifferentiableAt I TN (fun q => (⟨e,a q⟩ : TangentBundle IN N)) p :=
    ((fixedTangentFiber e).mdifferentiableAt (by simp)).comp p ha
  have right : MDifferentiableAt I TY (fun q => (⟨z q,0⟩ : TangentBundle IY Y.carrier)) p :=
    ((Bundle.contMDiff_zeroSection (n := 1) ℂ (TangentSpace IY : Y.carrier → Type u)).mdifferentiableAt
      one_ne_zero).comp p hz
  have hs : MDifferentiableAt (ModelWithCorners.prod TN TY) (ModelWithCorners.tangent INY) swap (V p) :=
    (contMDiff_equivTangentBundleProd_symm (n := 1)).mdifferentiableAt one_ne_zero
  have openProj : IsOpen (Bundle.TotalSpace.proj ⁻¹' U : Set (TangentBundle INY _)) :=
    hU.preimage (FiberBundle.continuous_proj _ _)
  have hpV : swap (V p) ∈ (Bundle.TotalSpace.proj ⁻¹' U : Set (TangentBundle INY _)) := hp
  have H : MDifferentiableAt (ModelWithCorners.tangent INY) TY
      (tangentMapWithin INY IY k U) (swap (V p)) :=
    (((hk.contMDiffOn_tangentMapWithin (m := 1) le_top hU.uniqueMDiffOn) _ hpV).contMDiffAt
      (openProj.mem_nhds hpV)).mdifferentiableAt one_ne_zero
  have hnear : ∀ᶠ q in 𝓝 p, (e,z q) ∈ U :=
    (continuousAt_const.prodMk hz.continuousAt).eventually_mem (hU.mem_nhds hp)
  have same : tangentMapWithin INY IY k U ∘ swap ∘ V =ᶠ[𝓝 p] fun q =>
      (⟨z q, mfderiv IN IY (fun g : N => k (g,z q)) e (a q)⟩ :
        TangentBundle IY Y.carrier) := by
    filter_upwards [he,hnear] with q hq hqU
    apply Bundle.TotalSpace.ext
    · exact hq
    · have ht : MDifferentiableAt IN INY (fun t : N => (t,z q)) e :=
        mdifferentiableAt_id.prodMk mdifferentiableAt_const
      have hkq := ((hk _ hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
      have h := mfderiv_comp e hkq ht
      have hv := congrArg (fun L : D →L[ℂ] Y.model => L (a q)) h
      rw [mfderiv_prod_left] at hv
      apply heq_of_eq
      change mfderivWithin INY IY k U (e,z q) (a q,0) = _
      rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hqU)]
      exact hv.symm
  exact (H.comp p (hs.comp p (left.prodMk right))).congr_of_eventuallyEq same.symm

/-- The true tangent of a holomorphic action, with a coefficient depending on the base. -/
theorem orbit_section_holomorphic [Group G.carrier] [MulAction G.carrier Y.carrier]
    (actHol : ContMDiff IGY IY ⊤ (fun p : G.carrier × Y.carrier => p.1 • p.2))
    (a : S.carrier → G.model) (p : S.carrier × Y.carrier) (ha : MDifferentiableAt IS IG a p.1) :
    MDifferentiableAt ISY TY (fun q => (⟨q.2,
      mfderiv IG IY (fun g : G.carrier => g • q.2) 1 (a q.1)⟩ : TangentBundle IY Y.carrier)) p :=
  orbit_section_holomorphicAt (fun p => p.1 • p.2) 1 univ isOpen_univ
    actHol.contMDiffOn Prod.snd (a ∘ Prod.fst) p mdifferentiableAt_snd
    (ha.comp p mdifferentiableAt_fst) (mem_univ _) (Filter.Eventually.of_forall fun _ => one_smul _ _)

end NonlinearHodge.PaperGeometry.AssociatedHiggs
