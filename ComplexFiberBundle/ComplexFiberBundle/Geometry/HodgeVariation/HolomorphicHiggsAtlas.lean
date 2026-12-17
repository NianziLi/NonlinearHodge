import ComplexFiberBundle.Geometry.HodgeVariation.FramedThetaOverlap

noncomputable section
open Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    {c : X → OpenPartialHomeomorph X ℂ} {L : LieCharts G}


/-- A holomorphic principal Higgs pair given by a cover of the curve
and transition functions from the second chart to the first. -/
structure HolomorphicHiggsAtlas (c : X → OpenPartialHomeomorph X ℂ) (L : LieCharts G) where
  U : X → Set X
  op : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
  dom : ∀ i, U i ⊆ (c i).source
  t : X → X → X → G
  Φ : X → ℂ → Coord L.dim
  cocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    t i j x * t j k x = t i k x
  hol : ∀ i j x, x ∈ U i → x ∈ U j →
    L.HolInGroup (t i j ∘ (c i).symm) (c i x)
  analytic : ∀ i x, x ∈ U i → AnalyticAt ℂ (Φ i) (c i x)
  glue : ∀ i j x, x ∈ U i → x ∈ U j →
    Φ i (c i x) = L.frameAd (t i j x)
      (deriv (c j ∘ (c i).symm) (c i x) • Φ j (c j x))

namespace HolomorphicHiggsAtlas
variable (A : HolomorphicHiggsAtlas c L)

theorem self (i x : X) (h : x ∈ A.U i) : A.t i i x = 1 := by
  apply mul_left_cancel (a := A.t i i x)
  rw [A.cocycle i i i x h h h,mul_one]

theorem continuous (i j x : X) (h : x ∈ A.U i) (k : x ∈ A.U j) :
    ContinuousAt (A.t i j) x := by
  apply ((A.hol i j x h k).1.comp (f := ⇑(c i)) ((c i).continuousAt (A.dom i h))).congr_of_eventuallyEq
  filter_upwards [(c i).open_source.mem_nhds (A.dom i h)] with y hy
  simp only [Function.comp_apply,(c i).left_inv hy]

/-- The underlying principal bundle. In the change from i to j the
matrix of left translation is the transition from i to j. -/
def core [IsTopologicalGroup G] : FiberBundleCore X X G where
  baseSet := A.U
  isOpen_baseSet := A.op
  indexAt := id
  mem_baseSet_at := A.mem
  coordChange i j x g := A.t j i x * g
  coordChange_self i x h g := by rw [A.self i x h,one_mul]
  coordChange_comp i j k x h g := by
    rw [← mul_assoc,A.cocycle k j i x h.2 h.1.2 h.1.1]
  continuousOn_coordChange i j := by
    intro p hp
    exact (((A.continuous j i p.1 hp.1.2 hp.1.1).comp continuousAt_fst).mul continuousAt_snd).continuousWithinAt

theorem core_right [IsTopologicalGroup G] (i j x : X) (a b : G) :
    A.core.coordChange i j x (a*b) = A.core.coordChange i j x a * b :=
  (mul_assoc _ _ _).symm

end HolomorphicHiggsAtlas

variable {D Δ : Type*} [TopologicalSpace D] [Group Δ] [MulAction Δ D] {π : D → X}

/-- Compatibility of a holomorphic Higgs pair with chosen local
sections of the covering space, a flat monodromy and a smooth frame. -/
def FromSheets (A : HolomorphicHiggsAtlas c L) (π : D → X) (M : Δ →* G)
    (τ : X → ℂ → D) (g : X → ℂ → G) : Prop :=
  (∀ i x, x ∈ A.U i → π (τ i (c i x)) = x) ∧
  ∀ i j x, x ∈ A.U i → x ∈ A.U j →
    ∃ γ : Δ, τ i (c i x) = γ • τ j (c j x) ∧
      A.t i j x = (g i (c i x))⁻¹ * (M γ * g j (c j x))

omit [TopologicalSpace X] [TopologicalSpace D] in
theorem deck_product (hfree : ∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b)
    (hπ : ∀ (γ : Δ) d, π (γ • d) = π d)
    {a b d : D} {r s t : Δ} (hr : a = r • b) (hs : b = s • d) (ht : a = t • d) :
    r * s = t := by
  have h : π a = π d := by rw [ht,hπ]
  exact (hfree d a h).unique (by rw [mul_smul,← hs,← hr]) ht.symm


end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
