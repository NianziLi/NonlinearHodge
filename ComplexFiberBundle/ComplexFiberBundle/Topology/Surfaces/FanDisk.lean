import ComplexFiberBundle.Topology.Surfaces.CommutatorPolygonVertexLink

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

/-- A compact fan with the prescribed corner identifications is a closed disk.
The radial coordinate gives the norm in this disk. -/
theorem fanDisk {g : ℕ} (hg : 1 ≤ g) {X : Type} [TopologicalSpace X] [T2Space X]
    (B : Side g × I × I → X) (hc : Continuous B) (hs : Function.Surjective B)
    (join : ∀ i r, B (i,1,r) = B (cornerStep i,0,r))
    (zero : ∀ i j s t, B (i,s,0) = B (j,t,0))
    (fib : ∀ i j s t r u, B (i,s,r) = B (j,t,u) →
      r = u ∧ (r = 0 ∨ cornerClass (i,s) = cornerClass (j,t))) :
    ∃ h : X ≃ₜ Metric.closedBall (0 : ℂ) 1,
      ∀ i t r, ‖(h (B (i,t,r)) : ℂ)‖ = (r : ℝ) := by
  obtain ⟨e⟩ := cornerLink_circle hg
  have hnorm (r : I) (v : Circle) : ‖(r : ℝ) • (v : ℂ)‖ = (r : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg r.2.1, Circle.norm_coe, mul_one]
  let A : Side g × I × I → Metric.closedBall (0 : ℂ) 1 := fun p =>
    ⟨(p.2.2 : ℝ) • (e (cornerClass (p.1,p.2.1)) : ℂ), by
      rw [mem_closedBall_zero_iff, hnorm]
      exact p.2.2.2.2⟩
  have hn (i : Side g) (t r : I) : ‖(A (i,t,r) : ℂ)‖ = (r : ℝ) :=
    hnorm r (e (cornerClass (i,t)))
  have ha : Continuous A := by
    have hq : Continuous (cornerClass (g := g)) := continuous_def.mpr (fun _ h => h)
    have hd : Continuous (fun p : Side g × I × I => e (cornerClass (p.1,p.2.1))) :=
      e.continuous.comp (hq.comp (continuous_fst.prodMk continuous_snd.fst))
    exact (continuous_snd.snd.subtype_val.smul hd.subtype_val).subtype_mk _
  have hf : ∀ x y, B x = B y → A x = A y := by
    rintro ⟨i,s,r⟩ ⟨j,t,u⟩ h
    obtain ⟨rfl,he⟩ := fib i j s t r u h
    apply Subtype.ext
    change (r : ℝ) • (e (cornerClass (i,s)) : ℂ) = (r : ℝ) • (e (cornerClass (j,t)) : ℂ)
    rcases he with rfl | he
    · simp
    · rw [he]
  have hb : ∀ x y, A x = A y → B x = B y := by
    rintro ⟨i,s,r⟩ ⟨j,t,u⟩ h
    have hr : r = u := Subtype.ext (by rw [← hn i s r, h, hn])
    subst u
    by_cases hz : r = 0
    · subst r
      exact zero i j s t
    have hr0 : (r : ℝ) ≠ 0 := fun he => hz (Subtype.ext he)
    have he : cornerClass (i,s) = cornerClass (j,t) := by
      apply e.injective
      apply Subtype.ext
      have hh := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (r : ℝ)⁻¹ • (z : ℂ)) h
      change (r : ℝ)⁻¹ • (r : ℝ) • (e (cornerClass (i,s)) : ℂ) =
        (r : ℝ)⁻¹ • (r : ℝ) • (e (cornerClass (j,t)) : ℂ) at hh
      rwa [inv_smul_smul₀ hr0, inv_smul_smul₀ hr0] at hh
    let f : CornerLink g → X := Quot.lift (r := cornerIdentification (g := g))
      (fun p => B (p.1,p.2,r)) (by
        rintro _ _ ⟨k,rfl,rfl⟩
        exact join k r)
    exact congrArg f he
  have hsurj : Function.Surjective A := by
    intro z
    obtain ⟨v,hv⟩ : ∃ v : Circle, ‖(z : ℂ)‖ • (v : ℂ) = (z : ℂ) := by
      by_cases hz : (z : ℂ) = 0
      · exact ⟨1,by simp [hz]⟩
      have h0 := norm_ne_zero_iff.mpr hz
      refine ⟨⟨‖(z : ℂ)‖⁻¹ • (z : ℂ),?_⟩,smul_inv_smul₀ h0 _⟩
      change ‖(z : ℂ)‖⁻¹ • (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h0]
    obtain ⟨⟨i,t⟩,hi⟩ := Quot.exists_rep (e.symm v)
    change cornerClass (i,t) = e.symm v at hi
    refine ⟨(i,t,⟨‖(z : ℂ)‖,norm_nonneg _,mem_closedBall_zero_iff.mp z.2⟩),?_⟩
    apply Subtype.ext
    change ‖(z : ℂ)‖ • (e (cornerClass (i,t)) : ℂ) = (z : ℂ)
    rw [hi,e.apply_symm_apply,hv]
  obtain ⟨s,hs'⟩ := hs.hasRightInverse
  let F := A ∘ s
  have he (p) : F (B p) = A p := hf _ _ (hs' (B p))
  have hF : Continuous F := by
    rw [(hc.isClosedMap.isQuotientMap hc hs).continuous_iff, show F ∘ B = A from funext he]
    exact ha
  have hbij : Function.Bijective F := by
    constructor
    · intro x y h
      exact (hs' x).symm.trans ((hb _ _ h).trans (hs' y))
    · intro z
      obtain ⟨p,rfl⟩ := hsurj z
      exact ⟨B p,he p⟩
  let _ : CompactSpace X := by
    have h := isCompact_range hc
    rw [hs.range_eq] at h
    exact ⟨h⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij) hF,?_⟩
  intro i t r
  change ‖(F (B (i,t,r)) : ℂ)‖ = (r : ℝ)
  rw [he,hn]

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
