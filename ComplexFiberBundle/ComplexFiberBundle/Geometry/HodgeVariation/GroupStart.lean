import ComplexFiberBundle.Geometry.HodgeVariation.TangentSemisimple
import ComplexFiberBundle.Geometry.Mabuchi.MaximalCompactOnCover
import ComplexFiberBundle.Geometry.Mabuchi.OrbitCompactVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.CartanCocharacter

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open NzLean.NonlinearHarmonicMetrics.Definition515
open ComplexFiberBundle.Algebra.LieGroups CartanConjugation Ray
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G : Type} [Group G] [TopologicalSpace G]

/-- With a rank-zero torus the projection is a finite central quotient
with a globally holomorphic inverse. -/
theorem torusZero (d : ℕ) [ChartedSpace (Vec d) G] :
    FiniteCentralQuotient (Vec d) (Vec d) (MonoidHom.snd (Torus 0) G) := by
  let q := MonoidHom.snd (Torus 0) G
  have inj : Function.Injective q := fun _ _ h => Prod.ext (Subsingleton.elim _ _) h
  have fin : Finite q.ker := by
    apply Finite.of_injective (fun _ : q.ker => ())
    exact fun a b _ => Subtype.ext (inj ((MonoidHom.mem_ker.mp a.property).trans (MonoidHom.mem_ker.mp b.property).symm))
  refine ⟨fun g => ⟨(1,g),rfl⟩,fin,?_,Prod.snd,fun _ => rfl,fun x =>
    mdifferentiable_snd (asPoint x),?_⟩
  · intro k hk x
    have eq : k = 1 := inj (hk.trans (map_one q).symm)
    rw [eq,one_mul,mul_one]
  · intro a
    refine ⟨fun g => (1,g),Prod.ext (Subsingleton.elim _ _) rfl,?_,?_,
      Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ =>
        Prod.ext (Subsingleton.elim _ _) rfl⟩
    · change MDifferentiableAt 𝓘(ℂ,Vec d) 𝓘(ℂ,Vec 0) (fun _ : G => torusVec (1 : Torus 0)) (q a)
      exact mdifferentiableAt_const
    · exact mdifferentiableAt_id

variable [IsTopologicalGroup G] [ConnectedSpace G] [T2Space G] (L : LieCharts G)

/-- The semisimplicity criterion for de Rham charts implies the finite central
product hypothesis with zero torus rank, for the original group and atlas. -/
theorem reductive (ss : SemisimpleGroup G) :
    letI := L.charts
    IsComplexReductive (Coord L.dim) G := by
  let := L.charts
  have := L.analytic
  have := L.countable
  have hm : HolMul (Coord L.dim) G :=
    (contMDiff_mul (I := 𝓘(ℂ,Coord L.dim)) (n := ⊤)).mdifferentiable (by simp)
  have hi : MDifferentiable 𝓘(ℂ,Coord L.dim) 𝓘(ℂ,Coord L.dim) (fun x : G => x⁻¹) :=
    (contMDiff_inv (I := 𝓘(ℂ,Coord L.dim)) (n := ⊤)).mdifferentiable (by simp)
  exact ⟨hm,hi,0,L.dim,G,inferInstance,inferInstance,L.charts,inferInstance,L.countable,
    L.regular,hm,hi,tangentSemisimple ss,_,torusZero (G := G) L.dim⟩

/-- Holomorphicity in the supplied coordinates holds for the canonical
exponential used to construct destabilising cocharacters. -/
theorem compatibleCanonical :
    letI := L.charts
    letI := L.countable
    letI := L.regular
    ∀ hG : IsComplexReductive (Coord L.dim) G, CompatibleExponential (cartanExpChart hG).choose L := by
  let := L.charts
  have := L.countable
  have := L.regular
  intro hG g
  let c := (cartanExpChart hG).choose
  have hf : MDifferentiable 𝓘(ℂ,Coord L.dim) 𝓘(ℂ,Coord L.dim) c.exp :=
    (cartanExpChart hG).choose_spec.2.2
  have hh : MDifferentiableAt 𝓘(ℂ,Coord L.dim) 𝓘(ℂ,Coord L.dim)
      (fun v => g * c.exp v) 0 :=
    (hG.1 (g,c.exp 0)).comp (f := fun v => (g,c.exp v)) 0 (mdifferentiableAt_const.prodMk (hf 0))
  have hs : g * c.exp 0 ∈ (chartAt (Coord L.dim) g).source := by
    rw [c.exp_zero,mul_one]
    exact mem_chart_source _ _
  exact mdifferentiableAt_iff_differentiableAt.mp
    (((mdifferentiable_chart (I := 𝓘(ℂ,Coord L.dim)) g).mdifferentiableAt hs).comp 0 hh)

/-- A connected semisimple group in the de Rham atlas admits a compact
real form in the smooth curve velocity convention of the heat flow. -/
theorem compactVelocity (ss : SemisimpleGroup G) :
    ∃ K : Subgroup G, CompactRealFormVelocity L.manifold K := by
  let := L.charts
  have := L.analytic
  have := L.countable
  have := L.regular
  have hG := L.reductive ss
  have hs : Semisimple (Coord L.dim) G := tangentSemisimple ss
  obtain ⟨K,_,hK⟩ := maximalCompactSmall L.dim G hG.1 hG.2.1 hs ⊥
    (by rw [Subgroup.coe_bot]; exact isCompact_singleton)
  obtain ⟨c,_,_,he,hd,ht,_⟩ := (cartanCoordinatesOnCosets hG K hK).2
  exact ⟨K,orbitCompactVelocity L.manifold K ⟨hK.1,compactLie c K hK.1,he,hd,ht⟩⟩

/-- The group inputs of the irreducible harmonic map theorem, obtained in
the charts used to define irreducibility of the monodromy. -/
theorem groupStart (ss : SemisimpleGroup G) :
    letI := L.charts
    letI := L.countable
    ∃ i : LieGroup 𝓘(ℂ,Coord L.dim) ∞ G, letI := i
    ∃ hG : IsComplexReductive (Coord L.dim) G,
      (∃ K : Subgroup G, CompactRealFormVelocity L.manifold K) ∧
      CompatibleExponential (cartanExpChart hG).choose L := by
  let := L.charts
  have := L.analytic
  have := L.countable
  exact ⟨inferInstance,L.reductive ss,L.compactVelocity ss,L.compatibleCanonical (L.reductive ss)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
end
