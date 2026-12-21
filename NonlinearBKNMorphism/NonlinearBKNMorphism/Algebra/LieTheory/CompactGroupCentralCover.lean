import NonlinearBKNMorphism.Algebra.LieTheory.ComplexificationComponents
import NonlinearBKNMorphism.Algebra.LieTheory.CompactTensorIntegration
import NonlinearBKNMorphism.Algebra.LieTheory.TorusProductCover
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv 2602.13838v3, Associated bundles, Definition 2.34,
source line 1051. This is the finite central covering step for the
compact group in the complexification description of reductivity.

The compact realization includes the strong deformation retractions
with torus factors. Taking zero torus factors gives the retraction of S
onto its compact real form. The kernel is tested in the full complex
product using the actual inclusions of both factors.
-/

noncomputable section
open Set Filter Topology TopologicalSpace LieAlgebra
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.Algebra.CompactFormPolarRetraction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups
open CentralCover CompactIntegration

universe u v w

private lemma complementarySum {E A B : Type*} [LieRing E] [LieAlgebra ℝ E]
    (Z M : LieIdeal ℝ E) (h : IsCompl Z M) (u : A → E) (v : B → E)
    (hu : ∀ x : E, x ∈ Z ↔ ∃ a : A, u a = x)
    (hv : ∀ x : E, x ∈ M ↔ ∃ b : B, v b = x)
    (iu : Function.Injective u) (iv : Function.Injective v) :
    Function.Bijective (fun p : A × B => u p.1 + v p.2) := by
  have uz (a : A) : u a ∈ Z := (hu _).mpr ⟨a,rfl⟩
  have vm (b : B) : v b ∈ M := (hv _).mpr ⟨b,rfl⟩
  constructor
  · rintro ⟨a,b⟩ ⟨a',b'⟩ he
    change u a + v b = u a' + v b' at he
    have hd : u a - u a' = v b' - v b := by
      calc
        u a - u a' = (u a + v b) - u a' - v b := by abel
        _ = v b' - v b := by rw [he]; abel
    have hi : u a - u a' ∈ Z ⊓ M := by
      refine ⟨Z.toSubmodule.sub_mem (uz a) (uz a'),?_⟩
      rw [hd]
      exact M.toSubmodule.sub_mem (vm b') (vm b)
    rw [h.inf_eq_bot] at hi
    have e1 : u a = u a' := sub_eq_zero.mp (show u a - u a' = 0 from hi)
    rw [e1] at he
    exact Prod.ext (iu e1) (iv (add_left_cancel he))
  · intro x
    have hx : x ∈ Z ⊔ M := by rw [h.sup_eq_top]; trivial
    have hs : x ∈ Z.toSubmodule ⊔ M.toSubmodule := hx
    obtain ⟨z,hz,m,hm,he⟩ := Submodule.mem_sup.mp hs
    obtain ⟨a,rfl⟩ := (hu z).mp hz
    obtain ⟨b,rfl⟩ := (hv m).mp hm
    exact ⟨(a,b),he⟩

private lemma kernelInComplexCenter {S K : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [T2Space S] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] {r : ℕ} (P : Subgroup S) [ConnectedSpace P]
    (π : RealCenter.Torus r × P →* K) (hπ : FiniteCovering π)
    (hc : ∀ p : P, p ∈ Subgroup.center P → p.val ∈ Subgroup.center S)
    (x : RealCenter.Torus r × P) (hx : x ∈ π.ker) :
    ((fun j : Fin r => (x.1 j).val),x.2.val) ∈
      Subgroup.center ((Fin r → ℂˣ) × S) := by
  letI : IsTopologicalGroup (RealCenter.Torus r × P) := torusProductTopology r P
  let i : P →* RealCenter.Torus r × P := {
    toFun := fun p => (1,p)
    map_one' := rfl
    map_mul' := by
      intro p q
      exact Prod.ext (one_mul _).symm rfl }
  have hi : Continuous i := continuous_const.prodMk continuous_id
  have hp : x.2 ∈ Subgroup.center P := by
    apply Subgroup.mem_center_iff.mpr
    intro p
    exact congrArg Prod.snd (kernelCommutes π hπ i hi ⟨x,hx⟩ p)
  have hz := hc x.2 hp
  apply Subgroup.mem_center_iff.mpr
  intro y
  exact Prod.ext (mul_comm _ _) (Subgroup.mem_center_iff.mp hz y.2)

/-- A compact real Lie group with connected complexification is connected
and has a finite smooth central covering by a torus times a simply connected
compact real form of a simply connected complex semisimple group. -/
theorem compactGroupCentralCover (E : Type v) (K : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CompactSpace K] [ChartedSpace E K] [IsManifold 𝓘(ℝ,E) ∞ K]
    [LieGroup 𝓘(ℝ,E) ∞ K] (G : ComplexManifold.{w}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [ConnectedSpace G.carrier]
    (i : K →* G.carrier) (hi : ComplexificationMap E K G i) :
    ConnectedSpace K ∧
    ∃ (r : ℕ) (S : ComplexManifold.{v}) (_ : Group S.carrier)
      (_ : LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier),
      letI : IsTopologicalGroup S.carrier := {
        continuous_mul := (contMDiff_mul (I := 𝓘(ℂ,S.model)) (n := ⊤)).continuous
        continuous_inv := (contMDiff_inv (I := 𝓘(ℂ,S.model)) (n := ⊤)).continuous }
      letI : LieGroup 𝓘(ℂ,S.model) ∞ S.carrier := inferInstance
      letI : CompleteSpace S.model := FiniteDimensional.completeSpace ℂ S.model
      ConnectedSpace S.carrier ∧ SimplyConnectedSpace S.carrier ∧
      SemisimpleAtIdentity S ∧
      ∃ (B : S.model →L[ℂ] S.model →L[ℂ] S.model)
        (V : Submodule ℝ S.model) (P : Subgroup S.carrier),
        (∀ x y : GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier,
          B x y = (⁅x,y⁆ : GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier)) ∧
        RealForm B V ∧ CompactRealization S B V P ∧ SimplyConnectedSpace P ∧
        ∃ a : ChartedSpace V P,
          letI : ChartedSpace V P := a
          LieGroup 𝓘(ℝ,V) ∞ P ∧
          ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,S.model) ∞ P.subtype ∧
          (∀ x : V, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,S.model) P.subtype 1 x = x.val) ∧
          (∀ x y : V, (tangentBracket ℝ V P x y).val = B x.val y.val) ∧
          ∃ π : RealCenter.Torus r × P →* K,
            SmoothOnTorus E V π ∧ FiniteCovering π ∧
            ∀ x ∈ π.ker, ((fun j : Fin r => (x.1 j).val),x.2.val) ∈
              Subgroup.center ((Fin r → ℂˣ) × S.carrier) := by
  have hconn := connectedOfComplexification E K G i hi
  letI : ConnectedSpace K := hconn
  letI := chartLieRing E K
  letI := chartLieAlgebra E K
  let m := commutatorIdeal E
  obtain ⟨hsplit,_,htensor⟩ := compactDerivedKillingForm E K
  obtain ⟨S,g,lg,conn,sc,ss,B,V,P,e,hB,form,realized,sP,he⟩ :=
    compactTensorModel m htensor
  letI : Group S.carrier := g
  letI : LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier := lg
  letI : IsTopologicalGroup S.carrier := {
    continuous_mul := (contMDiff_mul (I := 𝓘(ℂ,S.model)) (n := ⊤)).continuous
    continuous_inv := (contMDiff_inv (I := 𝓘(ℂ,S.model)) (n := ⊤)).continuous }
  letI : LieGroup 𝓘(ℂ,S.model) ∞ S.carrier := inferInstance
  letI : CompleteSpace S.model := FiniteDimensional.completeSpace ℂ S.model
  letI : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  letI : ConnectedSpace S.carrier := conn
  letI : CompactSpace P := realized.1
  letI : ConnectedSpace P := realized.2.1
  letI : SimplyConnectedSpace P := sP
  obtain ⟨atlas,lp,inc,dinc,br⟩ := realized.2.2.1
  letI : ChartedSpace V P := atlas
  letI : LieGroup 𝓘(ℝ,V) ∞ P := lp
  let a : V →ₗ[ℝ] E := m.toSubmodule.subtype.comp e.symm.toLinearMap
  have ha (x y : V) : a (tangentBracket ℝ V P x y) =
      tangentBracket ℝ E K (a x) (a y) := by
    obtain ⟨p,rfl⟩ := e.surjective x
    obtain ⟨q,rfl⟩ := e.surjective y
    have hv : tangentBracket ℝ V P (e p) (e q) = e ⁅p,q⁆ :=
      Subtype.ext ((br (e p) (e q)).trans (he p q).symm)
    rw [hv]
    change (e.symm (e ⁅p,q⁆)).val = tangentBracket ℝ E K
      (e.symm (e p)).val (e.symm (e q)).val
    simpa only [e.symm_apply_apply] using
      (show (⁅p,q⁆ : m).val = tangentBracket ℝ E K p.val q.val from rfl)
  obtain ⟨f,hf,hd⟩ := integrateRealLieHomomorphism V E P K a ha
  have df (x : V) : differential V E f x = (e.symm x).val := hd x
  have bij (r : ℕ) (L : (Fin r → ℝ) ≃ₗ[ℝ] (RealCenter.realFrame E K).center) :
      Function.Bijective (fun p : (Fin r → ℝ) × V =>
        (L p.1).val + differential V E f p.2) := by
    refine complementarySum (LieAlgebra.center ℝ E) m hsplit
      (fun t => (L t).val) (fun v => differential V E f v) ?_ ?_ ?_ ?_
    · intro x
      rw [← chartCenter E K x]
      constructor
      · intro hx
        exact ⟨L.symm ⟨x,hx⟩,congrArg Subtype.val (L.apply_symm_apply ⟨x,hx⟩)⟩
      · rintro ⟨t,rfl⟩
        exact (L t).property
    · intro x
      constructor
      · intro hx
        let z : m := ⟨x,hx⟩
        refine ⟨e z,?_⟩
        rw [df,e.symm_apply_apply] <;> rfl
      · rintro ⟨t,rfl⟩
        rw [df]
        exact (e.symm t).property
    · intro x y hxy
      exact L.injective (Subtype.ext hxy)
    · intro x y hxy
      change differential V E f x = differential V E f y at hxy
      rw [df,df] at hxy
      exact e.symm.injective (Subtype.ext hxy)
  obtain ⟨r,π,hsm,hcov⟩ := torusProductCover E K V P f hf bij
  refine ⟨hconn,r,S,g,lg,conn,sc,ss,B,V,P,hB,form,realized,sP,
    atlas,lp,inc,dinc,br,π,hsm,hcov,?_⟩
  exact kernelInComplexCenter P π hcov (ambientCenter S ss B V P form realized)

end ComplexFiberBundle.Algebra.LieGroups
end
