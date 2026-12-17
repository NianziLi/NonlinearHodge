import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import ComplexFiberBundle.Geometry.AssociatedBundles.RecoverLocalPrincipalForms
import ComplexFiberBundle.Geometry.AssociatedBundles.SmoothFiberwiseFieldCoefficients

noncomputable section

open scoped Manifold ContDiff Topology
open Filter
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.FiberwiseCoefficients
open NzLean.HolomorphicConnections.QuotientRecovery (jac)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry.ReducedActionFormRecovery

/- Li–Sheng, arXiv 2602.13838v3, §2, Associated bundles, Corollary 2.36,
   source line 1068. This is the recovery step for the effective
   adjoint-valued difference form in the proof of the isomorphism assertion.

   We use the principal geometry, associated fibers, vertical tangent spaces,
   holomorphic fields, RawMaps, RawForms and evaluation of the imported
   SmoothFiberwiseFieldCoefficients module. The tests for smoothness below
   are directly in its principal local products U × Y and the corresponding
   effective adjoint bundle products over U.

   The finite evaluation argument is applied to the quotient of the Lie
   algebra. This allows the ambient space H⁰(Y,TY) to have infinite dimension.
   The positive orbit differential agrees with the convention of the
   recovery statement. -/

universe u

section LinearReduction

variable {E V : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup V] [Module ℂ V]

/-- The Lie algebra modulo the ineffective infinitesimal action. -/
abbrev EffectiveModel (r : E →ₗ[ℂ] V) := E ⧸ (LinearMap.ker r)

/-- The reduced action obtained from the first isomorphism theorem. -/
def tauHat (r : E →ₗ[ℂ] V) : EffectiveModel r →ₗ[ℂ] V :=
  (LinearMap.range r).subtype.comp r.quotKerEquivRange.toLinearMap

private theorem tauHat_mk (r : E →ₗ[ℂ] V) (v : E) :
    tauHat r ((LinearMap.ker r).mkQ v) = r v := rfl

private theorem tauHat_injective (r : E →ₗ[ℂ] V) :
    Function.Injective (tauHat r) := by
  intro x y h
  apply r.quotKerEquivRange.injective
  exact Subtype.ext h

private theorem quotient_representative (r : E →ₗ[ℂ] V) (w : EffectiveModel r) :
    ∃ v : E, w = (LinearMap.ker r).mkQ v := by
  obtain ⟨v, hv⟩ := (r.quotKerEquivRange w).property
  refine ⟨v, tauHat_injective r ?_⟩
  rw [tauHat_mk]
  exact hv.symm

end LinearReduction

private theorem scalar_separates {E : Type*} [AddCommGroup E] [Module ℂ E]
    (v : E) (hv : v ≠ 0) : ∃ l : E →ₗ[ℂ] ℂ, l v ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ E
  by_contra h
  apply hv
  apply b.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  change b.coord i v = 0
  by_contra hi
  exact h ⟨b.coord i, hi⟩

/-- Smooth scalar observations separating vectors determine every scalar
    coefficient of a finite-dimensional vector-valued map. Each induction
    step projects away one observed direction. -/
private theorem smooth_of_separating_scalars
    {D W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (x : D) (f : D → W)
    (hf : ∀ w : W, w ≠ 0 → ∃ m : W →ₗ[ℂ] ℂ,
      m w ≠ 0 ∧ ContDiffAt ℝ ∞ (fun t => m (f t)) x)
    (l : W →ₗ[ℂ] ℂ) : ContDiffAt ℝ ∞ (fun t => l (f t)) x := by
  classical
  have hc (c : ℂ) : ContDiffAt ℝ ∞ (fun _ : D => c) x := by
    apply contDiffAt_const
  have aux : ∀ n : ℕ, ∀ P : Submodule ℂ W, Module.finrank ℂ P < n →
      ∀ g : D → W, (∀ t, g t ∈ P) →
      (∀ w : W, w ≠ 0 → ∃ m : W →ₗ[ℂ] ℂ,
        m w ≠ 0 ∧ ContDiffAt ℝ ∞ (fun t => m (g t)) x) →
      ContDiffAt ℝ ∞ (fun t => l (g t)) x := by
    intro n
    induction n with
    | zero =>
      intro P hP
      exact (Nat.not_lt_zero _ hP).elim
    | succ n ih =>
      intro P hP g hg hsep
      by_cases hzero : ∀ t, g t = 0
      · simp only [hzero]
        exact hc _
      obtain ⟨z, hz⟩ := not_forall.mp hzero
      obtain ⟨m, hmz, hm⟩ := hsep (g z) hz
      let v : W := (m (g z))⁻¹ • g z
      have hv : v ∈ P := P.smul_mem _ (hg z)
      have hmv : m v = 1 := by
        change m ((m (g z))⁻¹ • g z) = 1
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hmz]
      let P' : Submodule ℂ W := P ⊓ LinearMap.ker m
      have hlt : P' < P := by
        refine lt_of_le_not_ge inf_le_left ?_
        intro hle
        have hz' : g z ∈ P' := hle (hg z)
        exact hmz (LinearMap.mem_ker.mp hz'.2)
      have hP' : Module.finrank ℂ P' < n :=
        lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt)
          (Nat.le_of_lt_succ hP)
      let r : D → W := fun t => g t - m (g t) • v
      have hr : ∀ t, r t ∈ P' := by
        intro t
        refine ⟨P.sub_mem (hg t) (P.smul_mem _ hv), ?_⟩
        change m (g t - m (g t) • v) = 0
        rw [map_sub, map_smul, smul_eq_mul, hmv, mul_one, sub_self]
      have hrl : ContDiffAt ℝ ∞ (fun t => l (r t)) x := by
        refine ih P' hP' r hr ?_
        intro w hw
        obtain ⟨k, hkw, hk⟩ := hsep w hw
        refine ⟨k, hkw, ?_⟩
        simp only [r, map_sub, map_smul, smul_eq_mul]
        exact hk.sub (hm.mul (hc (k v)))
      have he : (fun t => l (g t)) =
          (fun t => l (r t) + m (g t) * l v) := by
        funext t
        change l (g t) = l (g t - m (g t) • v) + m (g t) * l v
        rw [map_sub, map_smul, smul_eq_mul, sub_add_cancel]
      rw [he]
      exact hrl.add (hm.mul (hc (l v)))
  exact aux _ ⊤ (Nat.lt_succ_self _) f (fun _ => by simp) hf

/-- The imported scalar regularity predicate is real smoothness after
    restricting scalars. -/
theorem scalarRegularity_iff {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℂ D] (x : D) (f : D → ℂ) :
    letI : NormedSpace ℝ D := NormedSpace.restrictScalars ℝ ℂ D
    CS x f ↔ ContDiffAt ℝ ∞ f x := Iff.rfl

/-- The tangent chart change is the complex Fréchet derivative. -/
theorem chartTangent_formula (M : ComplexManifold.{u}) (i j x : M.carrier)
    (v : M.model) :
    jac M i j x v =
      fderiv ℂ ((chartAt M.model i) ∘ (chartAt M.model j).symm)
        (chartAt M.model j x) v := rfl

/-- The td used by the imported transport is definitionally the complex
    manifold differential of the given biholomorphism. -/
theorem transport_is_mfderiv (M : ComplexManifold.{u}) (a : Reparam M)
    (v : VectorFields M) (y : M.carrier) :
    NzLean.ComplexGeometry.FiberwiseCoefficients.transport a v y =
      (mfderiv 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) a.e (a.e.symm y) :
        M.model →L[ℂ] M.model) (v (a.e.symm y)) := rfl

/-- Scalar tangent coordinate in a holomorphic chart precomposed with
    a biholomorphism e. The field first undergoes the pushforward by e. -/
def holChartScalar (M : ComplexManifold.{u}) (e : M.carrier ≃ M.carrier)
    (a : M.carrier) (l : M.model →ₗ[ℂ] ℂ) (v : VectorFields M)
    (z : M.model) : ℂ :=
  let x := (chartAt M.model a).symm z
  l (jac M a x x ((mfderiv 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) e (e.symm x) :
    M.model →L[ℂ] M.model) (v (e.symm x))))

/-- Unfold the imported H⁰(M,TM) completely into the holomorphic tangent
    chart condition. The identity equivalence gives the ordinary charts,
    and every other equivalence is required to be biholomorphic. -/
theorem holFields_chart_iff (M : ComplexManifold.{u}) (v : VectorFields M) :
    v ∈ HolFields M ↔
      ∀ (e : M.carrier ≃ M.carrier),
        MDifferentiable 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) e →
        MDifferentiable 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) e.symm →
        ∀ (a : M.carrier) (l : M.model →ₗ[ℂ] ℂ) (z : M.model),
          z ∈ (chartAt M.model a).target →
          CS z (holChartScalar M e a l v) ∧
          DifferentiableAt ℂ (holChartScalar M e a l v) z := by
  constructor
  · intro hv e he hi a l z hz
    exact hv (⟨e, he, hi⟩ : Reparam M) a l z hz
  · intro hv b a l z hz
    exact hv b.e b.holo b.holoInv a l z hz

/-- The field components in the local product tests below use exactly
    the tangent coordinate change from the native chart at the point. -/
theorem fieldComponent_formula (M : ComplexManifold.{u}) (a : M.carrier)
    (l : M.model →ₗ[ℂ] ℂ) (z : M.model) (w : VectorFields M) :
    component M a l z w =
      l (jac M a ((chartAt M.model a).symm z) ((chartAt M.model a).symm z)
        (w ((chartAt M.model a).symm z))) := rfl

/-- The adjoint action in tangent coordinates at the identity. -/
def adjointAt (G : ComplexManifold.{u}) [Group G.carrier] (g : G.carrier) :
    G.model →L[ℂ] G.model :=
  mfderiv 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
    (fun h : G.carrier => g * h * g⁻¹) (1 : G.carrier)

/-- The action in the statement is the positive differential of g ↦ g • y. -/
def IsOrbitDifferential (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (ρ : G.model →ₗ[ℂ] HolFields Y) : Prop :=
  ∀ (ξ : G.model) (y : Y.carrier), (ρ ξ).val y =
    (mfderiv 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model)
      (fun g : G.carrier => g • y) (1 : G.carrier) : G.model →L[ℂ] Y.model) ξ

private theorem tangent_chain (M N P : ComplexManifold.{u})
    (f : M.carrier → N.carrier) (k : N.carrier → P.carrier)
    (x : M.carrier) (v : M.model)
    (hf : MDifferentiableAt 𝓘(ℂ,M.model) 𝓘(ℂ,N.model) f x)
    (hk : MDifferentiableAt 𝓘(ℂ,N.model) 𝓘(ℂ,P.model) k (f x)) :
    (mfderiv 𝓘(ℂ,M.model) 𝓘(ℂ,P.model) (k ∘ f) x : M.model →L[ℂ] P.model) v =
      (mfderiv 𝓘(ℂ,N.model) 𝓘(ℂ,P.model) k (f x) : N.model →L[ℂ] P.model)
        ((mfderiv 𝓘(ℂ,M.model) 𝓘(ℂ,N.model) f x : M.model →L[ℂ] N.model) v) := by
  have h := mfderiv_comp x hk hf
  exact congrArg (fun d : M.model →L[ℂ] P.model => d v) h

variable {T S G Y : ComplexManifold.{u}} [Group G.carrier]
  [MulAction G.carrier Y.carrier]

section PrincipalPresentation

open CategoryTheory

/-- Construct the imported bundle data from the ordinary holomorphic
    principal atlas of the parent corollary. The morphisms pr and R are
    holomorphic maps of the ambient complex manifolds. Both directions of
    every whole-fiber trivialization are holomorphic on their open domains.
    This constructor exhibits all fields of the imported principal geometry. -/
def bundleOfCharts
    (pr : T ⟶ S)
    (c : S.carrier → Bundle.Trivialization G.carrier pr.toFun)
    (hc : ∀ a : S.carrier, a ∈ (c a).baseSet)
    (hf : ∀ (a : S.carrier) (t : T.carrier), t ∈ (c a).source →
      MDifferentiableAt 𝓘(ℂ,T.model) (𝓘(ℂ,S.model).prod 𝓘(ℂ,G.model)) (c a) t)
    (hi : ∀ (a : S.carrier) (q : S.carrier × G.carrier), q ∈ (c a).target →
      MDifferentiableAt (𝓘(ℂ,S.model).prod 𝓘(ℂ,G.model)) 𝓘(ℂ,T.model)
        (c a).toOpenPartialHomeomorph.symm q)
    (R : G.carrier → (T ⟶ T))
    (ho : ∀ (g : G.carrier) (t : T.carrier),
      pr.toFun ((R g).toFun t) = pr.toFun t)
    (hr : ∀ (a : S.carrier) (t : T.carrier), t ∈ (c a).source →
      ∀ g : G.carrier, (c a ((R g).toFun t)).2 = (c a t).2 * g)
    (hm : MDifferentiable (𝓘(ℂ,G.model).prod 𝓘(ℂ,G.model)) 𝓘(ℂ,G.model)
      (fun z : G.carrier × G.carrier => z.1 * z.2))
    (hj : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) (fun g : G.carrier => g⁻¹))
    (ha : MDifferentiable (𝓘(ℂ,G.model).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,Y.model)
      (fun z : G.carrier × Y.carrier => z.1 • z.2)) : BundleData T S G Y where
  principal :=
    { projection := pr
      chart := c
      covers := hc
      forward := hf
      inverse := hi
      right := R
      right_over := ho
      right_label := hr
      mul_hol := hm
      inv_hol := hj }
  holAct := ha

end PrincipalPresentation

/-- For an arbitrary imported principal geometry, the only further datum
    needed by BundleData is holomorphicity of the given action on Y. -/
theorem bundleDataForPrincipal_iff
    (P : NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry T S G) :
    (∃ B : BundleData T S G Y, B.principal = P) ↔
    MDifferentiable (𝓘(ℂ,G.model).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,Y.model)
      (fun z : G.carrier × Y.carrier => z.1 • z.2) := by
  constructor
  · rintro ⟨B, _⟩
    exact B.holAct
  · intro ha
    exact ⟨bundleOfCharts (T := T) (S := S) (G := G) (Y := Y)
      P.projection P.chart P.covers P.forward P.inverse P.right P.right_over
      P.right_label P.mul_hol P.inv_hol ha, rfl⟩

private theorem orbit_mdifferentiable (A : BundleData T S G Y)
    (y : Y.carrier) (t : G.carrier) :
    MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model)
      (fun h : G.carrier => h • y) t := by
  have hi : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
      (id : G.carrier → G.carrier) t := mdifferentiableAt_id
  have hy : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model)
      (fun _ : G.carrier => y) t := by
    apply mdifferentiableAt_const
  exact (A.holAct (t, y)).comp t (hi.prodMk hy)

/-- Differentiate (g h g⁻¹) • (g • y) = g • (h • y) at h = 1. -/
private theorem orbit_transport (A : BundleData T S G Y)
    (ρ : G.model →ₗ[ℂ] HolFields Y)
    (hρ : IsOrbitDifferential G Y ρ) (g : G.carrier) (ξ : G.model)
    (y : Y.carrier) :
    (ρ (adjointAt G g ξ)).val (g • y) =
      (mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
        (fun z : Y.carrier => g • z) y : Y.model →L[ℂ] Y.model) ((ρ ξ).val y) := by
  have hm := A.principal.mul_hol
  let c : G.carrier → G.carrier := fun h => g * h * g⁻¹
  let d : G.carrier → Y.carrier := fun h => h • (g • y)
  let a : G.carrier → Y.carrier := fun h => h • y
  let b : Y.carrier → Y.carrier := fun z => g • z
  have hi : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
      (id : G.carrier → G.carrier) 1 := mdifferentiableAt_id
  have hconst (w : G.carrier) : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
      (fun _ : G.carrier => w) 1 := by
    apply mdifferentiableAt_const
  have hl : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
      (fun h : G.carrier => g * h) 1 :=
    (hm (g, 1)).comp (1 : G.carrier) ((hconst g).prodMk hi)
  have hc : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c 1 :=
    (hm (g * 1, g⁻¹)).comp (1 : G.carrier) (hl.prodMk (hconst g⁻¹))
  have he : d ∘ c = b ∘ a := by
    funext h
    change (g * h * g⁻¹) • (g • y) = g • (h • y)
    simp [mul_smul]
  have hc1 : c 1 = 1 := by simp [c]
  have ha1 : a 1 = y := by simp [a]
  have hleft := tangent_chain G G Y c d 1 ξ hc
    (orbit_mdifferentiable A (g • y) (c 1))
  have hright := tangent_chain G Y Y a b 1 ξ
    (orbit_mdifferentiable A y 1) ((A.actChart g).holo (a 1))
  rw [he, hc1] at hleft
  rw [ha1] at hright
  rw [hρ (adjointAt G g ξ) (g • y), hρ ξ y]
  exact hleft.symm.trans hright

/-- Adjoint transport preserves equality modulo the kernel. In particular
    the transition law for effective adjoint coefficients is independent
    of the chosen representatives. -/
theorem adjointQuotient_wellDefined (A : BundleData T S G Y)
    (ρ : G.model →ₗ[ℂ] HolFields Y)
    (hρ : IsOrbitDifferential G Y ρ) (g : G.carrier) (ξ η : G.model)
    (h : (LinearMap.ker ρ).mkQ ξ = (LinearMap.ker ρ).mkQ η) :
    (LinearMap.ker ρ).mkQ (adjointAt G g ξ) =
      (LinearMap.ker ρ).mkQ (adjointAt G g η) := by
  have he := congrArg (fun w : EffectiveModel ρ => tauHat ρ w) h
  change ρ ξ = ρ η at he
  apply tauHat_injective ρ
  rw [tauHat_mk, tauHat_mk]
  apply Subtype.ext
  funext z
  obtain ⟨y, rfl⟩ : ∃ y : Y.carrier, g • y = z :=
    ⟨g⁻¹ • z, smul_inv_smul _ _⟩
  change (ρ (adjointAt G g ξ)).val (g • y) =
    (ρ (adjointAt G g η)).val (g • y)
  rw [orbit_transport A ρ hρ g ξ y, orbit_transport A ρ hρ g η y, he]

variable (A : BundleData T S G Y)

/-- In every principal product the projection agrees locally with the
    holomorphic first coordinate of the forward trivialization. -/
theorem projection_in_chart (a : S.carrier) (t : T.carrier)
    (ht : t ∈ (A.principal.chart a).source) :
    (A.principal.projection.toFun =ᶠ[𝓝 t]
      (fun x : T.carrier => (A.principal.chart a x).1)) ∧
    MDifferentiableAt 𝓘(ℂ,T.model) 𝓘(ℂ,S.model)
      (fun x : T.carrier => (A.principal.chart a x).1) t := by
  let e := A.principal.chart a
  constructor
  · filter_upwards [e.toOpenPartialHomeomorph.open_source.mem_nhds ht] with x hx
    exact (e.proj_toFun x hx).symm
  · have h : ContMDiffAt (𝓘(ℂ,S.model).prod 𝓘(ℂ,G.model)) 𝓘(ℂ,S.model) ⊤
        (fun z : S.carrier × G.carrier => z.1) (e t) := contMDiff_fst (e t)
    exact (h.mdifferentiableAt (by simp)).comp t (A.principal.forward a t ht)

private theorem unit_mem_target (a s : S.carrier)
    (hs : s ∈ (A.principal.chart a).baseSet) :
    (s, (1 : G.carrier)) ∈ (A.principal.chart a).target := by
  rw [(A.principal.chart a).target_eq]
  simpa using hs

/-- The principal local section in the product indexed by a. -/
def localSection (a s : S.carrier) : T.carrier :=
  (A.principal.chart a).toOpenPartialHomeomorph.symm (s, (1 : G.carrier))

theorem localSection_properties (a s : S.carrier)
    (hs : s ∈ (A.principal.chart a).baseSet) :
    A.principal.projection.toFun (localSection A a s) = s ∧
    localSection A a s ∈ (A.principal.chart a).source ∧
    A.principal.chart a (localSection A a s) = (s, (1 : G.carrier)) := by
  let e := A.principal.chart a
  have ht := unit_mem_target A a s hs
  have he := e.toOpenPartialHomeomorph.map_target ht
  have hr := e.toOpenPartialHomeomorph.right_inv ht
  exact ⟨(e.proj_toFun _ he).symm.trans (congrArg Prod.fst hr), he, hr⟩

/-- The local section is holomorphic throughout its open base set. -/
theorem localSection_holomorphic (a s : S.carrier)
    (hs : s ∈ (A.principal.chart a).baseSet) :
    MDifferentiableAt 𝓘(ℂ,S.model) 𝓘(ℂ,T.model) (localSection A a) s := by
  have hi : MDifferentiableAt 𝓘(ℂ,S.model) 𝓘(ℂ,S.model)
      (id : S.carrier → S.carrier) s := mdifferentiableAt_id
  have hc : MDifferentiableAt 𝓘(ℂ,S.model) 𝓘(ℂ,G.model)
      (fun _ : S.carrier => (1 : G.carrier)) s := by
    apply mdifferentiableAt_const
  exact (A.principal.inverse a (s, 1) (unit_mem_target A a s hs)).comp s
    (hi.prodMk hc)

/-- The local frame as an element of the principal fiber. Outside its
    chart we use the chart centered at the point to give a total function.
    Every smoothness test is taken inside the original open chart. -/
def localFrame (a s : S.carrier) : A.P s := by
  classical
  exact
    if hs : s ∈ (A.principal.chart a).baseSet then
      ⟨localSection A a s, (localSection_properties A a s hs).1⟩
    else
      ⟨localSection A s s, (localSection_properties A s s (A.principal.covers s)).1⟩

theorem localFrame_val (a s : S.carrier)
    (hs : s ∈ (A.principal.chart a).baseSet) :
    (localFrame A a s).val = localSection A a s := by
  classical
  unfold localFrame
  rw [dif_pos hs] <;> rfl

theorem principalFiber_nonempty (s : S.carrier) : Nonempty (A.P s) :=
  ⟨localFrame A s s⟩

/-- The ratio is the unique group element carrying p to q by right action. -/
theorem principalRatio_iff {s : S.carrier} (p q : A.P s) (g : G.carrier) :
    (A.principal.right g).toFun p.val = q.val ↔ g = A.ratio p q := by
  constructor
  · intro h
    have hs : A.shift p g = q := Subtype.ext h
    exact (A.ratio_shift p g).symm.trans
      (congrArg (fun r : A.P s => A.ratio p r) hs)
  · intro h
    rw [h]
    exact congrArg (fun r : A.P s => r.val) (A.shift_ratio p q)

/-- Equality of associated points is the usual orbit relation. -/
theorem associatedPoint_eq_iff {s : S.carrier} (p q : A.P s) (y z : Y.carrier) :
    A.point p y = A.point q z ↔
      ∃ g : G.carrier, (A.principal.right g).toFun p.val = q.val ∧ y = g • z := by
  constructor
  · intro h
    refine ⟨A.ratio p q, (principalRatio_iff A p q (A.ratio p q)).mpr rfl, ?_⟩
    exact (A.point_self p y).symm.trans
      (congrArg (fun x : A.Fiber s => x.val p) h)
  · rintro ⟨g, hg, hy⟩
    have hs : A.shift p g = q := Subtype.ext hg
    rw [hy, A.point_shift p g z, hs]

/-- The fiber equivalence given by the local frame realizes the standard
    associated product chart [(s,g),y] ↦ (s,g • y). -/
theorem associatedProduct_formula (a s : S.carrier)
    (hs : s ∈ (A.principal.chart a).baseSet) (p : A.P s) (y : Y.carrier) :
    A.point p y = A.point (localFrame A a s) ((A.principal.chart a p.val).2 • y) := by
  let q := localFrame A a s
  have hq : q.val = localSection A a s := localFrame_val A a s hs
  have hsrc : q.val ∈ (A.principal.chart a).source := by
    rw [hq]
    exact (localSection_properties A a s hs).2.1
  have hchart : A.principal.chart a q.val = (s, (1 : G.carrier)) := by
    rw [hq]
    exact (localSection_properties A a s hs).2.2
  have hr := (principalRatio_iff A q p (A.ratio q p)).mpr rfl
  have h := A.principal.right_label a q.val hsrc (A.ratio q p)
  rw [hr, hchart] at h
  have hlabel : (A.principal.chart a p.val).2 = A.ratio q p :=
    h.trans (one_mul _)
  rw [hlabel]
  exact (A.point_change q p y).symm

/-- Every associated point has a representative in P × Y. -/
theorem associatedPoint_surjective {s : S.carrier} (x : A.Fiber s) :
    ∃ (p : A.P s) (y : Y.carrier), A.point p y = x := by
  let p := localFrame A s s
  exact ⟨p, (A.point p).symm x, (A.point p).apply_symm_apply x⟩

/-- Fiber parametrizations change by holomorphic action maps. -/
theorem fiberTransition_holomorphic {s : S.carrier} (p q : A.P s) :
    MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (fun y : Y.carrier => (A.point p y).val q) := by
  intro y
  exact (A.actChart (A.ratio q p)).holo y

/-- Vertical tangent vectors are compatible tangent coordinates for the
    actual differentials of the fiber chart changes. -/
theorem verticalCoordinates_iff {s : S.carrier} (x : A.Fiber s)
    (w : A.P s → Y.model) :
    w ∈ A.Vertical x ↔ ∀ p q : A.P s,
      w p = (mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
        (fun y : Y.carrier => (A.point q y).val p) (x.val q) :
          Y.model →L[ℂ] Y.model) (w q) := Iff.rfl

/-- The q-coordinate of di_p is the derivative of the q-coordinate of i_p. -/
theorem di_coordinate {s : S.carrier} (p q : A.P s) (y : Y.carrier)
    (w : Y.model) :
    (A.di p y w).val q =
      (mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
        (fun z : Y.carrier => (A.point p z).val q) y :
          Y.model →L[ℂ] Y.model) w := rfl

/-- The imported pullback of a vertical map reads the inverse differential
    in the chosen frame. -/
theorem fiberField_di (F : A.RawMaps) (s : S.carrier) (p : A.P s)
    (u : TangentSpace 𝓘(ℂ,S.model) s) (y : Y.carrier) :
    A.fiberField p u F y = (A.di p y).symm (F ⟨s, A.point p y⟩ u) := rfl

/-- A constant tangent coordinate v in the chart centered at s, expressed
    in the native tangent coordinates at the varying point. -/
def baseTangent (M : ComplexManifold.{u}) (s : M.carrier) (z v : M.model) :
    TangentSpace 𝓘(ℂ,M.model) ((chartAt M.model s).symm z) :=
  jac M ((chartAt M.model s).symm z) s ((chartAt M.model s).symm z) v

/-- The vertical coefficient in the actual associated product U_a × Y.
    The base coordinate z belongs to the chart centered at s. -/
def chartField (F : A.RawMaps) (a s : S.carrier) (v z : S.model) :
    VectorFields Y :=
  A.fiberField (localFrame A a ((chartAt S.model s).symm z))
    (baseTangent S s z v) F

/-- A smooth complex-linear map f* T^{1,0}S → T^{1,0}_{X/S} with
    holomorphic fiber fields. Smoothness is the ordinary joint real
    smoothness of every scalar matrix entry in each local product.
    The products and their coordinates are identified in
    associatedProduct_formula, fiberField_di and fieldComponent_formula. -/
structure VerticalForm where
  val : A.RawMaps
  fiberwise : ∀ (s : S.carrier) (p : A.P s) (u : TangentSpace 𝓘(ℂ,S.model) s),
    A.fiberField p u val ∈ HolFields Y
  smooth : ∀ (a s : S.carrier), s ∈ (A.principal.chart a).baseSet →
    ∀ (v : S.model) (y : Y.carrier) (l : Y.model →ₗ[ℂ] ℂ),
      ContDiffAt ℝ ∞ (fun z : S.model × Y.model =>
        component Y y l z.2 (chartField A val a s v z.1)) (origin S s, origin Y y)

/-- Assemble the holomorphic fields in the imported associated coefficient
    bundle. Their transition law follows from the coordinates of a single
    vertical tangent vector at one associated point. -/
def fieldCoefficients (F : VerticalForm A) (s : S.carrier) :
    TangentSpace 𝓘(ℂ,S.model) s →ₗ[ℂ] A.Coeff s where
  toFun u := ⟨fun p => ⟨A.fiberField p u F.val, F.fiberwise s p u⟩, by
    intro p q y
    have hpoint : A.point p (A.ratio p q • y) = A.point q y :=
      A.point_change p q y
    have hy : (A.point q y).val q = y := A.point_self q y
    have hv := (F.val ⟨s, A.point q y⟩ u).property p q
    rw [hy] at hv
    change (F.val ⟨s, A.point p (A.ratio p q • y)⟩ u).val p = _
    rw [hpoint]
    exact hv⟩
  map_add' := by
    intro u v
    apply Subtype.ext
    funext p
    apply Subtype.ext
    funext y
    exact congrArg (fun w : A.Vertical (A.point p y) => w.val p)
      (map_add (F.val ⟨s, A.point p y⟩) u v)
  map_smul' := by
    intro c u
    apply Subtype.ext
    funext p
    apply Subtype.ext
    funext y
    exact congrArg (fun w : A.Vertical (A.point p y) => w.val p)
      (map_smul (F.val ⟨s, A.point p y⟩) c u)

/-- The H⁰(Y,TY)-valued coefficient in frame p. -/
def coefficientAt (F : VerticalForm A) (s : S.carrier) (p : A.P s) :
    TangentSpace 𝓘(ℂ,S.model) s →ₗ[ℂ] HolFields Y :=
  (A.pack p).symm.toLinearMap.comp (fieldCoefficients A F s)

theorem coefficientAt_apply (F : VerticalForm A) (s : S.carrier) (p : A.P s)
    (u : TangentSpace 𝓘(ℂ,S.model) s) (y : Y.carrier) :
    (coefficientAt A F s p u).val y =
      (A.di p y).symm (F.val ⟨s, A.point p y⟩ u) := rfl

/-- The recovered coefficient form is uniquely characterized by evaluation.
    This uses the evaluation and frame identities of the imported module. -/
theorem fieldCoefficients_characterization (F : VerticalForm A) (α : A.RawForms) :
    A.evaluation α = F.val ↔ α = fieldCoefficients A F := by
  constructor
  · intro h
    funext s
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    funext p
    apply Subtype.ext
    exact (A.field_eval α p u).symm.trans
      (congrArg (fun f : A.RawMaps => A.fiberField p u f) h)
  · intro h
    rw [h]
    funext x
    rcases x with ⟨s, x⟩
    obtain ⟨p, y, rfl⟩ := associatedPoint_surjective A x
    apply LinearMap.ext
    intro u
    change A.pointEval (A.point p y) (fieldCoefficients A F s u) =
      F.val ⟨s, A.point p y⟩ u
    have hp : fieldCoefficients A F s u = A.pack p (coefficientAt A F s p u) :=
      ((A.pack p).apply_symm_apply (fieldCoefficients A F s u)).symm
    rw [hp, A.pointEval_pack, coefficientAt_apply]
    exact (A.di p y).apply_symm_apply _

/-- Evaluation at all points of Y determines the field in a given frame. -/
theorem coefficientAt_iff (F : VerticalForm A) (s : S.carrier) (p : A.P s)
    (u : TangentSpace 𝓘(ℂ,S.model) s) (w : HolFields Y) :
    w = coefficientAt A F s p u ↔
      ∀ y : Y.carrier, F.val ⟨s, A.point p y⟩ u = A.di p y (w.val y) := by
  constructor
  · intro h y
    rw [h, coefficientAt_apply]
    exact ((A.di p y).apply_symm_apply _).symm
  · intro h
    apply Subtype.ext
    funext y
    change w.val y = (A.di p y).symm (F.val ⟨s, A.point p y⟩ u)
    rw [h y]
    exact ((A.di p y).symm_apply_apply _).symm

/-- Restrict a smooth product-chart coefficient to a fixed fiber point.
    At the center of the fiber chart its tangent coordinate change is the
    identity. Thus every scalar evaluation of the recovered field is smooth. -/
private theorem scalar_sample (F : VerticalForm A) (a s : S.carrier)
    (hs : s ∈ (A.principal.chart a).baseSet)
    (v : S.model) (y : Y.carrier) (l : Y.model →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun z : S.model => l (chartField A F.val a s v z y))
      (origin S s) := by
  let e := chartAt Y.model y
  have hy : y ∈ e.source := mem_chart_source Y.model y
  have hid : (e ∘ e.symm) =ᶠ[𝓝 (e y)] (id : Y.model → Y.model) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hy)] with z hz
    exact e.right_inv hz
  have hd : fderiv ℂ (e ∘ e.symm) (e y) =
      fderiv ℂ (id : Y.model → Y.model) (e y) := by
    apply Filter.EventuallyEq.fderiv_eq
    exact hid
  have he : (fun z : S.model => l (chartField A F.val a s v z y)) =
      (fun z : S.model => component Y y l (origin Y y) (chartField A F.val a s v z)) := by
    funext z
    symm
    let w := chartField A F.val a s v z
    change l (fderiv ℂ (e ∘ (chartAt Y.model (e.symm (e y))).symm)
      (chartAt Y.model (e.symm (e y)) (e.symm (e y))) (w (e.symm (e y)))) = l (w y)
    rw [e.left_inv hy]
    change l (fderiv ℂ (e ∘ e.symm) (e y) (w y)) = l (w y)
    rw [hd, fderiv_id] <;> rfl
  rw [he]
  have hbase : ContDiffAt ℝ ∞ (fun z : S.model => z) (origin S s) := by
    apply contDiffAt_id
  have hfixed : ContDiffAt ℝ ∞ (fun _ : S.model => origin Y y) (origin S s) := by
    apply contDiffAt_const
  have hi : ContDiffAt ℝ ∞ (fun z : S.model => (z, origin Y y)) (origin S s) :=
    hbase.prodMk hfixed
  let j : S.model → S.model × Y.model := fun z => (z, origin Y y)
  let H : S.model × Y.model → ℂ := fun z =>
    component Y y l z.2 (chartField A F.val a s v z.1)
  have hj : ContDiffAt ℝ ∞ j (origin S s) := hi
  have hH : ContDiffAt ℝ ∞ H (j (origin S s)) := F.smooth a s hs v y l
  have hcomp : ContDiffAt ℝ ∞ (H ∘ j) (origin S s) :=
    hH.comp (origin S s) hj
  exact hcomp

variable (ρ : G.model →ₗ[ℂ] HolFields Y)

/-- Frame coefficients of a complex-linear form with quotient Lie algebra values. -/
abbrev FrameValues := (s : S.carrier) → A.P s →
  TangentSpace 𝓘(ℂ,S.model) s →ₗ[ℂ] EffectiveModel ρ

/-- A representative ξ in frame p · g describes the same associated value
    as Ad_g ξ in frame p. The action on representatives descends by
    adjointQuotient_wellDefined. -/
def AdDescent (b : FrameValues A ρ) : Prop :=
  ∀ (s : S.carrier) (p : A.P s) (g : G.carrier)
      (u : TangentSpace 𝓘(ℂ,S.model) s) (ξ : G.model),
    b s (A.shift p g) u = (LinearMap.ker ρ).mkQ ξ →
    b s p u = (LinearMap.ker ρ).mkQ (adjointAt G g ξ)

/-- Quotient-valued coefficient in the principal product indexed by a. -/
def chartValue (b : FrameValues A ρ) (a s : S.carrier) (v z : S.model) :
    EffectiveModel ρ :=
  b ((chartAt S.model s).symm z) (localFrame A a ((chartAt S.model s).symm z))
    (baseTangent S s z v)

/-- Smoothness of every scalar matrix coefficient in the local products
    U_a × (𝔤 / ker ρ), tested at every base point of U_a. -/
def SmoothValues (b : FrameValues A ρ) : Prop :=
  ∀ (a s : S.carrier), s ∈ (A.principal.chart a).baseSet →
    ∀ (v : S.model) (l : EffectiveModel ρ →ₗ[ℂ] ℂ),
      ContDiffAt ℝ ∞ (fun z : S.model => l (chartValue A ρ b a s v z)) (origin S s)

/-- The equivariant-frame description of A^{1,0}(S, ad P / n_P), with
    ordinary smoothness in the local associated bundle trivializations. -/
abbrev EffectiveForms :=
  {b : FrameValues A ρ // AdDescent A ρ b ∧ SmoothValues A ρ b}

/-- Membership of the entire field pulled back by i_p in the image of ρ. -/
def ImageCondition (F : VerticalForm A) : Prop :=
  ∀ (s : S.carrier) (p : A.P s) (u : TangentSpace 𝓘(ℂ,S.model) s),
    coefficientAt A F s p u ∈ LinearMap.range ρ

/-- The equation β_s(u) = [p, ξ + ker ρ] is expressed in the frame p. -/
def Represents (F : VerticalForm A) (β : EffectiveForms A ρ) : Prop :=
  ∀ (s : S.carrier) (p : A.P s) (u : TangentSpace 𝓘(ℂ,S.model) s)
      (ξ : G.model),
    β.val s p u = (LinearMap.ker ρ).mkQ ξ →
    ∀ y : Y.carrier, F.val ⟨s, A.point p y⟩ u = A.di p y ((ρ ξ).val y)

def IsLift (F : VerticalForm A) (b : FrameValues A ρ) : Prop :=
  ∀ (s : S.carrier) (p : A.P s) (u : TangentSpace 𝓘(ℂ,S.model) s),
    tauHat ρ (b s p u) = coefficientAt A F s p u

private theorem represents_iff (F : VerticalForm A) (β : EffectiveForms A ρ) :
    Represents A ρ F β ↔ IsLift A ρ F β.val := by
  constructor
  · intro h s p u
    obtain ⟨ξ, hξ⟩ := quotient_representative ρ (β.val s p u)
    rw [hξ, tauHat_mk]
    exact (coefficientAt_iff A F s p u (ρ ξ)).mpr (h s p u ξ hξ)
  · intro h s p u ξ hξ
    have hu := h s p u
    rw [hξ, tauHat_mk] at hu
    exact (coefficientAt_iff A F s p u (ρ ξ)).mp hu

/-- Apply the fixed linear inverse on the image of ρ to each recovered
    coefficient. The resulting map is complex-linear in the base tangent. -/
def inverseCoefficients (F : VerticalForm A) (h : ImageCondition A ρ F) :
    FrameValues A ρ :=
  fun s p => ρ.quotKerEquivRange.symm.toLinearMap.comp
    ((coefficientAt A F s p).codRestrict (LinearMap.range ρ) (h s p))

private theorem inverseCoefficients_lift (F : VerticalForm A) (h : ImageCondition A ρ F) :
    IsLift A ρ F (inverseCoefficients A ρ F h) := by
  intro s p u
  let w : LinearMap.range ρ := ⟨coefficientAt A F s p u, h s p u⟩
  exact congrArg (fun z : LinearMap.range ρ => z.val)
    (ρ.quotKerEquivRange.apply_symm_apply w)

/-- Equivariance of the orbit differential and injectivity of the reduced
    action give the principal transition law for the inverse coefficients. -/
private theorem lift_descends (hρ : IsOrbitDifferential G Y ρ) (F : VerticalForm A)
    (b : FrameValues A ρ) (hb : IsLift A ρ F b) : AdDescent A ρ b := by
  intro s p g u ξ hq
  have hframe : (fieldCoefficients A F s u).val (A.shift p g) = ρ ξ := by
    change coefficientAt A F s (A.shift p g) u = ρ ξ
    rw [← hb s (A.shift p g) u, hq, tauHat_mk]
  apply tauHat_injective ρ
  rw [hb s p u, tauHat_mk]
  apply Subtype.ext
  funext z
  obtain ⟨y, rfl⟩ : ∃ y : Y.carrier, g • y = z :=
    ⟨g⁻¹ • z, smul_inv_smul _ _⟩
  have hw := (fieldCoefficients A F s u).property p (A.shift p g) y
  rw [hframe, A.ratio_shift p g] at hw
  exact hw.trans (orbit_transport A ρ hρ g ξ y).symm

/-- Evaluations after the reduced action separate the quotient. They are
    smooth in every local base chart by restriction of the original joint
    coefficients to fixed fiber points. Finite-dimensionality is used only
    for the quotient of the Lie algebra. -/
private theorem lift_smooth (F : VerticalForm A) (b : FrameValues A ρ)
    (hb : IsLift A ρ F b) : SmoothValues A ρ b := by
  classical
  intro a s hs v l
  let c : S.model → EffectiveModel ρ := chartValue A ρ b a s v
  refine smooth_of_separating_scalars (origin S s) c ?_ l
  intro w hw
  obtain ⟨y, hy⟩ : ∃ y : Y.carrier, (tauHat ρ w).val y ≠ 0 := by
    by_contra hn
    apply hw
    apply tauHat_injective ρ
    rw [map_zero]
    apply Subtype.ext
    funext y
    change (tauHat ρ w).val y = 0
    by_contra hy
    exact hn ⟨y, hy⟩
  obtain ⟨k, hk⟩ := scalar_separates ((tauHat ρ w).val y) hy
  let ev : HolFields Y →ₗ[ℂ] ℂ :=
    { toFun := fun z => k (z.val y)
      map_add' := fun z z' => map_add k (z.val y) (z'.val y)
      map_smul' := fun a' z => map_smul k a' (z.val y) }
  refine ⟨ev.comp (tauHat ρ), hk, ?_⟩
  have he (z : S.model) : (tauHat ρ (c z)).val y = chartField A F.val a s v z y := by
    exact congrArg (fun w' : HolFields Y => w'.val y)
      (hb ((chartAt S.model s).symm z) (localFrame A a ((chartAt S.model s).symm z))
        (baseTangent S s z v))
  change ContDiffAt ℝ ∞ (fun z : S.model => k ((tauHat ρ (c z)).val y)) (origin S s)
  simp only [he]
  exact scalar_sample A F a s hs v y k

/-- The effective adjoint-valued difference form exists uniquely exactly
    when every pulled-back vertical field belongs to the infinitesimal
    image. A bijective reduced action makes this condition automatic for
    every smooth fiberwise holomorphic vertical map. This is the recovery
    assertion used in the isomorphism part of Corollary 2.36. -/
theorem recoverEffectiveAdjointFormInCharts (hρ : IsOrbitDifferential G Y ρ) :
    (∀ F : VerticalForm A,
      (∃! β : EffectiveForms A ρ, Represents A ρ F β) ↔ ImageCondition A ρ F) ∧
    (Function.Bijective (tauHat ρ) → ∀ F : VerticalForm A,
      ImageCondition A ρ F ∧ (∃! β : EffectiveForms A ρ, Represents A ρ F β)) := by
  have hiff : ∀ F : VerticalForm A,
      (∃! β : EffectiveForms A ρ, Represents A ρ F β) ↔ ImageCondition A ρ F := by
    intro F
    constructor
    · rintro ⟨β, hβ, _⟩
      intro s p u
      have hl := (represents_iff A ρ F β).mp hβ
      rw [← hl s p u]
      exact (ρ.quotKerEquivRange (β.val s p u)).property
    · intro h
      let b := inverseCoefficients A ρ F h
      have hb : IsLift A ρ F b := inverseCoefficients_lift A ρ F h
      let β : EffectiveForms A ρ :=
        ⟨b, lift_descends A ρ hρ F b hb, lift_smooth A ρ F b hb⟩
      refine ⟨β, (represents_iff A ρ F β).mpr hb, ?_⟩
      intro γ hγ
      have hg := (represents_iff A ρ F γ).mp hγ
      apply Subtype.ext
      funext s p
      apply LinearMap.ext
      intro u
      exact tauHat_injective ρ ((hg s p u).trans (hb s p u).symm)
  refine ⟨hiff, ?_⟩
  intro he F
  have h : ImageCondition A ρ F := by
    intro s p u
    obtain ⟨w, hw⟩ := he.2 (coefficientAt A F s p u)
    rw [← hw]
    exact (ρ.quotKerEquivRange w).property
  exact ⟨h, (hiff F).mpr h⟩

end NzLean.ComplexGeometry.ReducedActionFormRecovery

end
