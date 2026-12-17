import ComplexFiberBundle.Geometry.HodgeVariation.PairingDiscs
import ComplexFiberBundle.Geometry.HodgeVariation.AutomorphicCover

noncomputable section
open Set Function Filter TopologicalSpace Topology
open NonlinearHodge.PaperGeometry.Suspension
open ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
namespace ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S C Γ ι : Type} [TopologicalSpace S] [TopologicalSpace C]
    [Group Γ] [MulAction Γ C] (P : DeckCover S C Γ)
    {O : ι → Opens S} {f g : ι → S → ℂ} {x y : ι → ι → ℂ}
    {p q : Γ → ℂ} {F G : C → ℂ}
    (hx : HasJumps O f x) (hy : HasJumps O g y)
    (hF : ∀ (a : Γ) z, F (a • z) = F z + p a)
    (hG : ∀ (a : Γ) z, G (a • z) = G z + q a)
    (hf : ∀ i z, P.p z ∈ O i → ∀ᶠ w in 𝓝 z, F w - F z = f i (P.p w) - f i (P.p z))
    (hg : ∀ i z, P.p z ∈ O i → ∀ᶠ w in 𝓝 z, G w - G z = g i (P.p w) - g i (P.p z))

section Pullback
variable [SimplyConnectedSpace C] [LocallyPathConnectedSpace S] (cov : ∀ s, ∃ i, s ∈ O i)

include cov hx hy hg in
/-- A central term on overlaps corrects the product of a first jump
and a local primitive of the second period on the universal cover. -/
theorem split_cup (hc : CupExact O x y) :
    ∃ (b : ι → ι → ℂ) (r : ι → C → ℂ),
      (∀ i z, P.p z ∈ O i → ∀ᶠ w in 𝓝 z, r i w = r i z) ∧
      ∀ i j z, P.p z ∈ O i → P.p z ∈ O j →
        r j z - r i z = b i j + x i j * (g i (P.p z) - G z) := by
  obtain ⟨b,hb⟩ := hc
  let U : ι → Opens C := fun i => ⟨P.p ⁻¹' O i,(O i).isOpen.preimage P.cover.continuous⟩
  let w := fun i j z => b i j + x i j * (g i (P.p z) - G z)
  have : LocallyPathConnectedSpace C := locPathConnected_of_covering P.cover
  refine ⟨b,splitLocallyConstant C U (fun z => cov (P.p z)) w ?_ ?_⟩
  · intro i j z hi _
    filter_upwards [hg i z hi] with t ht
    unfold w
    rw [show g i (P.p t) - G t = g i (P.p z) - G z by linear_combination -ht]
  · intro i j k z hi hj hk
    have eq : x i k = x i j + x j k := by
      rw [←hx i k _ hi hk,←hx i j _ hi hj,←hx j k _ hj hk]
      ring
    unfold w
    rw [hb i j k _ hi hj hk,eq,←hy i j _ hi hj]
    ring

include hx hG hf cov in
omit [SimplyConnectedSpace C] [LocallyPathConnectedSpace S] in
/-- The deck increment of a split central term has one scalar value
after correction by the first local primitive. -/
theorem central_increment [PreconnectedSpace C]
    (b : ι → ι → ℂ) (r : ι → C → ℂ)
    (lc : ∀ i z, P.p z ∈ O i → ∀ᶠ w in 𝓝 z, r i w = r i z)
    (eq : ∀ i j z, P.p z ∈ O i → P.p z ∈ O j →
        r j z - r i z = b i j + x i j * (g i (P.p z) - G z))
    (a : Γ) (z₀ : C) :
    ∃ d : ℂ, ∀ i z, P.p z ∈ O i →
      d = r i (a • z) - r i z + (f i (P.p z) - F z) * q a := by
  choose j hj using cov
  let A := fun i z => r i (a • z) - r i z + (f i (P.p z) - F z) * q a
  let D := fun z => A (j (P.p z)) z
  have same (i z) (hi : P.p z ∈ O i) : D z = A i z := by
    let k := j (P.p z)
    have h₁ := eq i k z hi (hj _)
    have h₂ := eq i k (a • z) (by rwa [P.over_base]) (by rw [P.over_base]; exact hj _)
    rw [P.over_base,hG] at h₂
    change A k z = A i z
    unfold A
    linear_combination h₂ - h₁ + q a * (hx i k _ hi (hj _))
  have hd : IsLocallyConstant D := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    let i := j (P.p z)
    have hi : P.p z ∈ O i := hj _
    have ha : P.p (a • z) ∈ O i := by rwa [P.over_base]
    filter_upwards [P.cover.continuous.continuousAt.eventually ((O i).isOpen.eventually_mem hi),
      lc i z hi, (P.cont a).continuousAt.eventually (lc i (a • z) ha),hf i z hi]
      with w hw h₁ h₂ h₃
    rw [same i w hw,same i z hi]
    unfold A
    rw [h₁,h₂,show f i (P.p w) - F w = f i (P.p z) - F z by linear_combination -h₃]
  exact ⟨D z₀,fun i z hi => (hd.apply_eq_of_preconnectedSpace z₀ z).trans (same i z hi)⟩

include cov hx hy hF hG hf hg in
/-- The cup coboundary produces a solution of the Heisenberg lifting law. -/
theorem heisenberg_of_cup (hc : CupExact O x y) :
    ∃ b : Γ → ℂ, ∀ a c, b (a * c) = b a + b c + p a * q c := by
  obtain ⟨z⟩ := (inferInstance : Nonempty C)
  obtain ⟨b,r,lc,eq⟩ := split_cup P hx hy hg cov hc
  choose d hd using fun a => central_increment P hx hG hf cov b r lc eq a z
  obtain ⟨i,hi⟩ := cov (P.p z)
  refine ⟨fun a => p a * q a - d a,?_⟩
  intro a c
  have hp : p (a*c) = p a + p c := by
    have h := hF (a*c) z
    rw [mul_smul,hF,hF] at h
    linear_combination -h
  have hq : q (a*c) = q a + q c := by
    have h := hG (a*c) z
    rw [mul_smul,hG,hG] at h
    linear_combination -h
  have ha := hd a i (c • z) (by rwa [P.over_base])
  rw [P.over_base,hF] at ha
  dsimp only
  rw [hd (a*c) i z hi,ha,hd c i z hi,hp,hq,mul_smul]
  ring

end Pullback
end ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
end
