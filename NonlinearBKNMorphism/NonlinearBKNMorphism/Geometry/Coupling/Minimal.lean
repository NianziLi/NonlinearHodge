import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Minimal coupling on a bundle chart

The base projection in a smooth bundle chart is linear. The statements
below allow an arbitrary open chart domain. The curvature on commuting
base coordinate fields is the actual Lie bracket of the lifts.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open VectorField Set
open scoped Topology

variable {T B : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {x : T} {U : Set T}

abbrev TwoForm (T : Type*) [NormedAddCommGroup T] [NormedSpace ℝ T] :=
  T [⋀^Fin 2]→L[ℝ] ℝ

def pairing (W : T → TwoForm T) (H K : T → T) (z : T) : ℝ :=
  W z ![H z, K z]

/-- Cartan's formula for a two-form, specialized from Mathlib. -/
theorem cartan_two {W : T → TwoForm T} {H K V : T → T}
    (hW : DifferentiableAt ℝ W x)
    (hH : DifferentiableAt ℝ H x) (hK : DifferentiableAt ℝ K x)
    (hV : DifferentiableAt ℝ V x) :
    extDeriv W x ![H x, K x, V x] =
      fderiv ℝ (pairing W K V) x (H x) - fderiv ℝ (pairing W H V) x (K x) +
        fderiv ℝ (pairing W H K) x (V x) -
        W x ![lieBracket ℝ H K x, V x] + W x ![lieBracket ℝ H V x, K x] -
        W x ![lieBracket ℝ K V x, H x] := by
  let a : Fin 3 → T → T := ![H,K,V]
  have ha (i : Fin 3) : DifferentiableAt ℝ (a i) x := by
    fin_cases i
    · exact hH
    · exact hK
    · exact hV
  have e := extDeriv_apply_vectorField (n := 1) hW ha
  have s0 : Finset.Ici (0 : Fin 2) = {0, 1} := by decide
  have s1 : Finset.Ici (1 : Fin 2) = {1} := by decide
  rw [Fin.sum_univ_three, Fin.sum_univ_two, s0, s1,
    Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    Finset.sum_singleton, Finset.sum_singleton] at e
  have v3 (z : T) : (fun i => a i z) = ![H z, K z, V z] := by
    funext i
    fin_cases i <;> rfl
  have v0 (z : T) : (0 : Fin 3).removeNth ![H z, K z, V z] = ![K z,V z] := by
    funext i
    fin_cases i <;> rfl
  have v1 (z : T) : (1 : Fin 3).removeNth ![H z, K z, V z] = ![H z,V z] := by
    funext i
    fin_cases i <;> rfl
  have v2 (z : T) : (2 : Fin 3).removeNth ![H z, K z, V z] = ![H z,K z] := by
    funext i
    fin_cases i <;> rfl
  have w0 (v w : T) : (0 : Fin 2).removeNth ![v,w] = ![w] := by
    funext i
    fin_cases i
    rfl
  have w1 (v w : T) : (1 : Fin 2).removeNth ![v,w] = ![v] := by
    funext i
    fin_cases i
    rfl
  simp only [v3, Fin.castSucc_zero, show (1 : Fin 2).castSucc = (1 : Fin 3) by rfl,
    v0, v1, v2, w0, w1] at e
  rw [e]
  unfold pairing
  norm_num [a]
  ring

/-- Evaluation of an alternating two-form with swapped arguments. -/
theorem swap_two (w : TwoForm T) (u v : T) : w ![u,v] = -w ![v,u] := by
  have h : ![u,v] = ![v,u] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i
    fin_cases i <;> simp
  rw [h]
  exact w.toAlternatingMap.map_swap _ (by decide : (0 : Fin 2) ≠ 1)

theorem pairing_differentiable {W : T → TwoForm T} {H K : T → T}
    (hW : DifferentiableAt ℝ W x) (hH : DifferentiableAt ℝ H x)
    (hK : DifferentiableAt ℝ K x) : DifferentiableAt ℝ (pairing W H K) x := by
  let a : Fin 2 → T → T := ![H,K]
  have ha : ∀ i, DifferentiableAt ℝ (a i) x := by
    intro i
    fin_cases i
    · exact hH
    · exact hK
  have e (y : T) : (fun i => a i y) = ![H y,K y] := by
    funext i
    fin_cases i <;> rfl
  unfold pairing
  simpa only [e] using! hW.continuousAlternatingMap_apply ha

/-- A local lift of a constant vector in the base has vertical derivatives. -/
theorem derivative_vertical {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : F} (π : T →L[ℝ] B) {H : F → T} {b : B}
    (hH : DifferentiableAt ℝ H x) (h : ∀ᶠ y in 𝓝 x, π (H y) = b)
    (v : F) : π (fderiv ℝ H x v) = 0 := by
  have e : (π ∘ H) =ᶠ[𝓝 x] fun _ => b := h
  have eq := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x π.differentiableAt hH, π.fderiv, fderiv_fun_const] at eq
  exact DFunLike.congr_fun eq v

theorem bracket_vertical (π : T →L[ℝ] B) {H K : T → T} {b c : B}
    (hH : DifferentiableAt ℝ H x) (hK : DifferentiableAt ℝ K x)
    (h : ∀ᶠ y in 𝓝 x, π (H y) = b) (k : ∀ᶠ y in 𝓝 x, π (K y) = c) :
    π (lieBracket ℝ H K x) = 0 := by
  rw [lieBracket, map_sub, derivative_vertical π hK k, derivative_vertical π hH h, sub_zero]

/-- Minimal coupling. No prior Hamiltonian assumption on the curvature
is used. The closed two-form supplies its Hamiltonian potential. -/
theorem minimal_coupling {W : T → TwoForm T} (π : T →L[ℝ] B)
    {H K : T → T} {b c : B} (hW : DifferentiableAt ℝ W x)
    (closed : extDeriv W x = 0)
    (hH : DifferentiableAt ℝ H x) (hK : DifferentiableAt ℝ K x)
    (h : ∀ᶠ y in 𝓝 x, π (H y) = b) (k : ∀ᶠ y in 𝓝 x, π (K y) = c)
    (orthH : ∀ᶠ y in 𝓝 x, ∀ v, π v = 0 → W y ![H y, v] = 0)
    (orthK : ∀ᶠ y in 𝓝 x, ∀ v, π v = 0 → W y ![K y, v] = 0)
    (v : T) (hv : π v = 0) :
    fderiv ℝ (pairing W H K) x v = W x ![lieBracket ℝ H K x, v] := by
  let V : T → T := fun _ => v
  have hV : DifferentiableAt ℝ V x := differentiableAt_const _
  have eV : ∀ᶠ y in 𝓝 x, π (V y) = 0 := Filter.Eventually.of_forall fun _ => hv
  have a : pairing W H V =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    orthH.mono fun _ hy => hy v hv
  have b' : pairing W K V =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    orthK.mono fun _ hy => hy v hv
  have h1 : W x ![lieBracket ℝ H V x, K x] = 0 := by
    rw [swap_two, orthK.self_of_nhds _ (bracket_vertical π hH hV h eV), neg_zero]
  have h2 : W x ![lieBracket ℝ K V x, H x] = 0 := by
    rw [swap_two, orthH.self_of_nhds _ (bracket_vertical π hK hV k eV), neg_zero]
  have hc := cartan_two hW hH hK hV
  rw [closed, a.fderiv_eq, b'.fderiv_eq, fderiv_fun_const, h1, h2] at hc
  change (0 : ℝ) = 0 - 0 + fderiv ℝ (pairing W H K) x v -
    W x ![lieBracket ℝ H K x,v] + 0 - 0 at hc
  simpa only [sub_zero, add_zero, zero_add, sub_eq_zero] using hc.symm

/-- A single pair of commuting coordinate fields and their horizontal lifts
on a chart domain. The vertical test vectors range over the full kernel. -/
structure HorizontalPair (π : T →L[ℝ] B) (W : T → TwoForm T)
    (H K : T → T) (U : Set T) : Prop where
  domain : IsOpen U
  smoothW : DifferentiableOn ℝ W U
  closed : ∀ x ∈ U, extDeriv W x = 0
  smoothH : DifferentiableOn ℝ H U
  smoothK : DifferentiableOn ℝ K U
  liftH : ∃ b, ∀ x ∈ U, π (H x) = b
  liftK : ∃ c, ∀ x ∈ U, π (K x) = c
  orthH : ∀ x ∈ U, ∀ v, π v = 0 → W x ![H x, v] = 0
  orthK : ∀ x ∈ U, ∀ v, π v = 0 → W x ![K x, v] = 0

namespace HorizontalPair

variable {π : T →L[ℝ] B} {W : T → TwoForm T} {H K : T → T}
    (P : HorizontalPair π W H K U)
include P

theorem diff (hx : x ∈ U) : DifferentiableAt ℝ (pairing W H K) x :=
  pairing_differentiable (P.smoothW.differentiableAt (P.domain.mem_nhds hx))
    (P.smoothH.differentiableAt (P.domain.mem_nhds hx))
    (P.smoothK.differentiableAt (P.domain.mem_nhds hx))

theorem curvature_vertical (hx : x ∈ U) : π (lieBracket ℝ H K x) = 0 := by
  obtain ⟨b, hb⟩ := P.liftH
  obtain ⟨c, hc⟩ := P.liftK
  have hu := P.domain.eventually_mem hx
  exact bracket_vertical π (P.smoothH.differentiableAt hu)
    (P.smoothK.differentiableAt hu) (hu.mono hb) (hu.mono hc)

theorem vertical_derivative (hx : x ∈ U) (v : T) (hv : π v = 0) :
    fderiv ℝ (pairing W H K) x v = W x ![lieBracket ℝ H K x, v] := by
  obtain ⟨b, hb⟩ := P.liftH
  obtain ⟨c, hc⟩ := P.liftK
  have hu := P.domain.eventually_mem hx
  exact minimal_coupling π (P.smoothW.differentiableAt hu) (P.closed x hx)
    (P.smoothH.differentiableAt hu) (P.smoothK.differentiableAt hu)
    (hu.mono hb) (hu.mono hc) (hu.mono P.orthH) (hu.mono P.orthK) v hv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Existence and uniqueness of the correction ζ(v,w) on a connected
fiber chart. The parameterization i can be a nonlinear embedding. -/
theorem correction {D : Set F} (hD : IsOpen D) (hc : IsConnected D)
    {i : F → T} {s : B} (hi : DifferentiableOn ℝ i D) (hiU : MapsTo i D U)
    (hf : ∀ y ∈ D, π (i y) = s)
    {m : T → ℝ} (hm : DifferentiableOn ℝ m U)
    (hHam : ∀ x ∈ U, ∀ v, π v = 0 →
      fderiv ℝ m x v = - W x ![lieBracket ℝ H K x, v]) :
    ∃! Z : ℝ, ∀ y ∈ D, pairing W H K (i y) = -m (i y) + Z := by
  let g : F → ℝ := (pairing W H K + m) ∘ i
  have hg (y : F) (hy : y ∈ D) : DifferentiableAt ℝ g y :=
    ((P.diff (hiU hy)).add (hm.differentiableAt (P.domain.mem_nhds (hiU hy)))).comp
      y (hi.differentiableAt (hD.mem_nhds hy))
  have hzero : D.EqOn (fderiv ℝ g) 0 := by
    intro y hy
    have hiy := hi.differentiableAt (hD.mem_nhds hy)
    have hu := hiU hy
    have hm' := hm.differentiableAt (P.domain.mem_nhds hu)
    apply ContinuousLinearMap.ext
    intro v
    have hv := derivative_vertical π hiy ((hD.eventually_mem hy).mono hf) v
    unfold g
    rw [fderiv_comp y ((P.diff hu).add hm') hiy, fderiv_add (P.diff hu) hm',
      ContinuousLinearMap.comp_apply, add_apply,
      P.vertical_derivative hu _ hv, hHam _ hu _ hv, add_neg_cancel]
    rfl
  obtain ⟨Z, hZ⟩ := hD.exists_is_const_of_fderiv_eq_zero hc.isPreconnected
    (fun y hy => (hg y hy).differentiableWithinAt) hzero
  refine ⟨Z, ?_, ?_⟩
  · intro y hy
    rw [← hZ y hy]
    change _ = -m (i y) + (pairing W H K (i y) + m (i y))
    ring
  · intro Z' hZ'
    obtain ⟨y,hy⟩ := hc.nonempty
    rw [← hZ y hy]
    change Z' = pairing W H K (i y) + m (i y)
    rw [hZ' y hy]
    ring

end HorizontalPair

end NonlinearBKNMorphism.Coupling
