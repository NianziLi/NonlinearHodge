import NonlinearBKNMorphism.Algebra.LieTheory.CompactDerivedKillingForm
import NonlinearBKNMorphism.Analysis.ChernLu.OrbitToledo
import Batteries.Tactic.OpenPrivate

/-!
# The Killing form on the stabilizer

Average an auxiliary positive definite form over the compact stabilizer.
A local section allows differentiation along the stabilizer without a
separate Lie subgroup structure. The trace of each nonzero infinitesimal
isotropy operator squared is strictly negative by semisimplicity.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Coupling.Global Coupling.Associated Semisimple NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Algebra.LieGroups
open scoped Manifold ContDiff Topology InnerProductSpace

open private averagedForm continuousForm chartHausdorff from
  NonlinearBKNMorphism.Algebra.LieTheory.CompactDerivedKillingForm
open private skewSquareTrace from NonlinearBKNMorphism.Algebra.LieTheory.OrthogonalCommutator

universe u

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]

namespace Semisimple

open LieAlgebra

def killing (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E] : E →L[ℝ] E →L[ℝ] ℝ :=
  letI := tangentRing G E
  letI := tangentAlgebra G E
  continuousForm (killingForm ℝ E)

theorem killing_symmetric (v w : E) : killing G E v w = killing G E w v := by
  let _ := tangentRing G E
  let _ := tangentAlgebra G E
  change killingForm ℝ E v w = killingForm ℝ E w v
  rw [killingForm_apply_apply,killingForm_apply_apply,LinearMap.trace_comp_comm']

theorem killing_invariant (g : G) (v w : E) :
    killing G E (adjoint E g v) (adjoint E g w) = killing G E v w := by
  let _ := tangentRing G E
  let _ := tangentAlgebra G E
  let e : E ≃ₗ⁅ℝ⁆ E := {
    (adjoint E g).toLinearMap with
    invFun := adjoint E g⁻¹
    left_inv := by
      intro x
      change adjoint E g⁻¹ (adjoint E g x) = x
      rw [← adjoint_mul_apply,inv_mul_cancel,adjoint_one_apply]
    right_inv := by
      intro x
      change adjoint E g (adjoint E g⁻¹ x) = x
      rw [← adjoint_mul_apply,mul_inv_cancel,adjoint_one_apply]
    map_lie' := by
      intro x y
      change adjoint E g (Semisimple.bracket G E x y) =
        Semisimple.bracket G E (adjoint E g x) (adjoint E g y)
      rw [bracket_apply,bracket_apply,adjoint_commutator] }
  exact killingForm_of_equiv_apply e v w

theorem killing_neg_of_skew (hG : GroupSemisimple G E)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x)
    (hp : ∀ x, x ≠ 0 → 0 < B x x)
    {a : E} (ha : a ≠ 0)
    (hsk : ∀ x y, B (commutator G a x) y + B x (commutator G a y) = 0) :
    killing G E a a < 0 := by
  let _ := tangentRing G E
  let _ := tangentAlgebra G E
  let _ : LieAlgebra.IsSemisimple ℝ E := hG
  have hn : ∃ x, ad ℝ E a x ≠ 0 := by
    by_contra! he
    have hz : ad ℝ E a = 0 := LinearMap.ext he
    apply ha
    apply (killingForm ℝ E).toDual (IsKilling.killingForm_nondegenerate ℝ E) |>.injective
    ext x
    change killingForm ℝ E a x = killingForm ℝ E 0 x
    rw [killingForm_apply_apply,hz,LinearMap.zero_comp,map_zero,map_zero,LinearMap.zero_apply]
  change killingForm ℝ E a a < 0
  rw [killingForm_apply_apply]
  refine skewSquareTrace B hsym hp _ ?_ hn
  intro x y
  change B (Semisimple.bracket G E a x) y + B x (Semisimple.bracket G E a y) = 0
  rw [bracket_apply,bracket_apply]
  exact hsk x y

end Semisimple

namespace HomogeneousOrbit

variable {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)

local notation "V" => Y.model
local notation "o" => P.π 1

local instance : IsManifold 𝓘(ℝ,V) ∞ Y.carrier := Graphs.realBaseSmooth _ _

def isotropy : Subgroup G where
  carrier := {g | P.π g = P.π 1}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change P.π h = P.π 1 at hh
    change P.π (g*h) = P.π 1
    rw [← P.translate_project,hh,P.translate_project,mul_one]
    exact hg
  inv_mem' := by
    intro g hg
    change P.π g = P.π 1 at hg
    change P.π g⁻¹ = P.π 1
    calc P.π g⁻¹ = P.translate g⁻¹ (P.π 1) := by rw [P.translate_project,mul_one]
         _ = P.translate g⁻¹ (P.π g) := by rw [hg]
         _ = P.π 1 := by rw [P.translate_project,inv_mul_cancel]

theorem average (hK : IsCompact (P.isotropy : Set G)) :
    ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧
      (∀ x, x ≠ 0 → 0 < B x x) ∧
      ∀ g ∈ P.isotropy, ∀ x y, B (adjoint E g x) (adjoint E g y) = B x y := by
  let _ : IsTopologicalGroup G := by
    have a : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞
        (fun p : G × G => p.1) := contMDiff_fst
    have b : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞
        (fun p : G × G => p.2) := contMDiff_snd
    have i : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun g : G => g) := contMDiff_id
    exact { continuous_mul := (a.mul b).continuous,continuous_inv := i.inv.continuous }
  let _ : T2Space G := chartHausdorff E G
  let _ : CompactSpace P.isotropy := isCompact_iff_compactSpace.mp hK
  let A : P.isotropy →* (E →L[ℝ] E) := {
    toFun := fun g => adjoint E (g:G)
    map_one' := ContinuousLinearMap.ext fun x => adjoint_one_apply x
    map_mul' := fun g h => ContinuousLinearMap.ext fun x => adjoint_mul_apply (g:G) (h:G) x }
  have hc : Continuous A := by
    rw [continuous_clm_apply]
    intro b
    exact (smooth_adjoint_apply (K := G) b).continuous.comp continuous_subtype_val
  obtain ⟨B,hs,hp,hi⟩ := averagedForm A hc
  exact ⟨B,hs,hp,fun g hg => hi ⟨g,hg⟩⟩

set_option maxHeartbeats 650000 in
theorem vertical_skew (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hi : ∀ g ∈ P.isotropy, ∀ x y, B (adjoint E g x) (adjoint E g y) = B x y)
    {a : E} (ha : D E V P.π 1 a = 0) (x y : E) :
    B (commutator G a x) y + B x (commutator G a y) = 0 := by
  obtain ⟨σ,hs,he⟩ := P.localLift (o)
  let c := chartAt E (1:G)
  let q := c 1
  let d := (σ (o))⁻¹
  let T := fun z => adjoint E (σ (P.π (c.symm z)))⁻¹
  let U := fun (v z : E) => adjoint E (c.symm z) v
  let W := fun (v z : E) => T z (U v z)
  have hq : c.symm q = 1 := c.left_inv (mem_chart_source _ _)
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm q :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := (1:G))).contMDiffAt
      (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))
  have hT (v : E) : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (fun t => adjoint E (σ t)⁻¹ v) (o) :=
    ((smooth_adjoint_apply (K := G) v) _).comp _ hs.inv
  have hp : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ P.π 1 := P.smooth _
  have ht : ContDiffAt ℝ ∞ T q := by
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro v
    have hb := (hT v).comp 1 hp
    rw [← hq] at hb
    exact (contMDiffAt_iff_contDiffAt.mp (hb.comp q hc)).contDiffWithinAt
  have ht₀ : T q = adjoint E d := by simp only [T,hq,d]
  have h₀ (v : E) : U v q = v := by rw [show U v q = adjoint E (c.symm q) v from rfl,
    hq,adjoint_one_apply]
  have h₁ (v : E) : W v q = adjoint E d v := by unfold W; rw [ht₀,h₀]
  have hu (v : E) : DifferentiableAt ℝ (U v) q :=
    (contMDiffAt_iff_contDiffAt.mp
      (((smooth_adjoint_apply (K := G) v) _).comp _ hc)).differentiableAt (by simp)
  have hw (v : E) : DifferentiableAt ℝ (W v) q :=
    (ht.differentiableAt (by simp)).clm_apply (hu v)
  have hd (v : E) : fderiv ℝ (U v) q a = commutator G a v :=
    coord_deriv ((smooth_adjoint_apply (K := G) v).mdifferentiable (by simp) 1) a
  have hz (v : E) : fderiv ℝ (fun z => T z v) q a = 0 := by
    let F := fun t => adjoint E (σ t)⁻¹ v
    have hF : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) F (o) := (hT v).mdifferentiableAt (by simp)
    have hπ := hp.mdifferentiableAt (by simp)
    change fderiv ℝ ((F ∘ P.π) ∘ c.symm) q a = 0
    rw [coord_deriv (hF.comp 1 hπ),mfderiv_comp 1 hF hπ]
    change D V E F (o) (D E V P.π 1 a) = 0
    rw [ha,map_zero]
  have hdW (v : E) : fderiv ℝ (W v) q a = adjoint E d (commutator G a v) := by
    have h := (ht.differentiableAt (by simp)).hasFDerivAt
    have h₂ : fderiv ℝ (W v) q a =
        T q (fderiv ℝ (U v) q a) + fderiv ℝ (fun z => T z (U v q)) q a := by
      unfold W
      erw [(h.clm_apply (hu v).hasFDerivAt).fderiv,
        (h.clm_apply (hasFDerivAt_const (U v q) q)).fderiv]
      simp
    rw [h₂,ht₀,hz,add_zero,hd]
  have heq : (fun z => B (W x z) (W y z)) =ᶠ[𝓝 q] fun _ => B x y := by
    have hh : ContinuousAt (P.π ∘ c.symm) q := (P.smooth _).continuousAt.comp hc.continuousAt
    have he' : P.π ∘ σ =ᶠ[𝓝 (P.π (c.symm q))] id := by rw [hq]; exact he
    filter_upwards [hh.eventually he'] with z hz
    let g := c.symm z
    let h := σ (P.π g)
    have hmem : h⁻¹ * g ∈ P.isotropy := by
      change P.π (h⁻¹ * g) = P.π 1
      rw [← P.translate_project,← show P.π h = P.π g from hz,
        P.translate_project,inv_mul_cancel]
    have hh' := hi _ hmem x y
    rw [adjoint_mul_apply,adjoint_mul_apply] at hh'
    exact hh'
  have hmem : d ∈ P.isotropy := P.isotropy.inv_mem (show σ (o) ∈ P.isotropy from he.self_of_nhds)
  have H := (B.hasFDerivAt.comp q (hw x).hasFDerivAt).clm_apply (hw y).hasFDerivAt
  have e : fderiv ℝ (fun z => B (W x z) (W y z)) q a =
      B (W x q) (fderiv ℝ (W y) q a) + B (fderiv ℝ (W x) q a) (W y q) :=
    DFunLike.congr_fun H.fderiv a
  rw [heq.fderiv_eq,fderiv_const_apply,zero_apply,h₁,h₁,hdW,hdW,
    hi _ hmem,hi _ hmem,add_comm] at e
  exact e.symm

theorem killing_negative (hG : GroupSemisimple G E) (hk : IsCompact (P.isotropy : Set G))
    (a : E) (ha : D E V P.π 1 a = 0) (h₀ : a ≠ 0) : killing G E a a < 0 := by
  obtain ⟨B,hb,hp,hi⟩ := P.average hk
  exact killing_neg_of_skew hG B hb hp h₀ (P.vertical_skew (continuousForm B) hi ha)

end HomogeneousOrbit
end NonlinearBKNMorphism.ChernLu.Normal
