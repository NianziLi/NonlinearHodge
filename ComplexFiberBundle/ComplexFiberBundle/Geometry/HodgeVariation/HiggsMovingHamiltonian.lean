import ComplexFiberBundle.Geometry.HodgeVariation.HiggsMovingMixed

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {j : CurveAtlas S κ} [IsTopologicalGroup G] {Q : Parameter}

set_option maxHeartbeats 2400000


open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

variable [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {γ : ℂ → Q.Pts} {t : ℂ}

/-- The Hamiltonian identity on every velocity of a holomorphic family in
the geometric quotient. The vertical class is made from derivatives of
actual moving frames. Its pairing with Θ is the chart differential, for
all presentations of the family and all smooth charts at its center. -/
theorem moving_family_hamiltonian (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Q.Pts → Fiber F A j.e H e)
    (hw : fixed F A j.e H e Q w)
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
    (hx : Good F A j.e H e (w (γ t))) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    (∃ (r : Q.Pts → Subtype (stablePair A j.e H e F)) (f : Frames Q (fun _ => P) κ Z),
      (∀ y, Quot.mk _ (r y) = (w y).val) ∧ Nonempty (MovingFrames (j := j) r f (γ t))) ∧
    ∃! q : quadratic j, IsFrameVariation (j := j) hc w γ t q ∧
      ∀ (r : Q.Pts → Subtype (stablePair A j.e H e F)) (f : Frames Q (fun _ => P) κ Z),
        (∀ y, Quot.mk _ (r y) = (w y).val) →
        ∀ (M : MovingFrames (j := j) r f (γ t)) (n : ℕ)
          (B : Module.Basis (Fin n) ℂ Z) (ξ : RealTangent j),
          let H₀ := M.U.asPair pr hc (r (γ t)).property.1 B
          let J := M.frameJet pr hc hγ B
          let η₀ := M.refines.tangent ξ
          let d := omegaB H₀ (thetaClass H₀ η₀) J.tangent
          phiMu (M.U.asPrincipal pr hc B) η₀ (Quot.mk _ (reference H₀)) =
            fiberHamiltonian pr hc ξ (w (γ t)) ∧
          d = (1/2 : ℂ) * functional ξ q ∧
          HasDerivAt (fun s => fiberHamiltonian pr hc ξ (w (γ s))) d t ∧
          ∀ C : GeometricChart (fixed F A j.e H e), w (γ t) ∈ Set.range C.c →
            (∃ b : ℂ → C.D.Pts, ∀ᶠ s in 𝓝 t, C.c (b s) = w (γ s)) ∧
            ∀ b : ℂ → C.D.Pts, (∀ᶠ s in 𝓝 t, C.c (b s) = w (γ s)) →
              let v := deriv (fun s => (b s).val) t
              DifferentiableAt ℂ (fun s => (b s).val) t ∧
              dQuadratic (j := j) pr hc C (b t) v = (2 : ℂ) • q ∧
              d = fderiv ℂ (chartPull C (fiberHamiltonian pr hc ξ)) (b t).val v := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  constructor
  · obtain ⟨r,hr,f,hf⟩ := hw
    exact ⟨r,f,hr,moving_frames (j := j) (r := r) hf (γ t)⟩
  obtain ⟨q,⟨hq,hd,hc'⟩,_⟩ := geometric_family_derivative (j := j) pr hc w hw hγ hx
  refine ⟨q,⟨hq,?_⟩,fun q' hq' =>
    frameVariation_unique (j := j) (hc := hc) hw hq'.1 hq⟩
  intro r f hr M n B ξ
  have he := M.contraction pr hc hγ B hr hq ξ
  refine ⟨compare_hamiltonian (j := j) pr hc B _ _ (hr (γ t)) M.refines M.U ξ,
    he,?_,?_⟩
  · rw [he]
    exact hd ξ
  intro C hC
  obtain ⟨hex,h⟩ := hc' C hC
  refine ⟨hex,?_⟩
  intro b hb
  obtain ⟨h₁,h₂,h₃⟩ := h b hb
  exact ⟨h₁,h₂,he.trans (h₃ ξ).symm⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
