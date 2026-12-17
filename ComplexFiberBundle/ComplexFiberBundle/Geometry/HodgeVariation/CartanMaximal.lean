import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCartan
import ComplexFiberBundle.Analysis.HarmonicMaps.InvariantHadamardQuotient

noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}

/-- The specified compact real form is maximal. Its quotient geodesics
supply polar representatives for every coset of this same subgroup. -/
theorem Cartan.maximal (σ : Cartan L K) (ss : SemisimpleGroup G) : IsMaximalCompact K := by
  let Λ := LieCharts.ofComplex e L
  let := Λ.charts
  have := Λ.countable
  have := Λ.regular
  have := Λ.analytic
  have : LieGroup 𝓘(ℂ,Coord Λ.dim) ∞ G := inferInstance
  have hG := Λ.reductive ss
  have hK : CompactRealFormVelocity Λ.manifold K := σ
  have hk : IsCompact (K : Set G) := hK.1
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨X,a,b,hi,hsplit⟩ := compactForm_of_velocity Λ.manifold K hG hK
  let := a
  let := b
  obtain ⟨W,A,M,hπ,hs⟩ := realFormQuotientCharts hG K hk
  let := A
  let := M
  obtain ⟨h,hm,hinv,hJ,C,hn⟩ := complete_quotient X hG K hi hsplit W hπ hs
  have : IsClosed (K : Set G) := hk.isClosed
  have : T2Space (G ⧸ K) := inferInstance
  have : ConnectedSpace (G ⧸ K) :=
    Function.Surjective.connectedSpace QuotientGroup.mk_surjective hπ.continuous
  have : T2Space (TangentBundle 𝓘(ℝ,W) (G ⧸ K)) := tmHausdorff
  let o : G ⧸ K := QuotientGroup.mk (1 : G)
  apply maximalCompact_of_polar hG K hk
  intro z
  obtain ⟨v,hv⟩ := exp_surjective C hn o (QuotientGroup.mk z)
  obtain ⟨x,hx⟩ := (hJ 1).surjective v
  rw [← quotientFrame_eq_translatedFrame X (Coord Λ.dim) K W hπ hs] at hx
  subst v
  obtain ⟨f,h0,ha,ht,hd,hg⟩ :=
    canonicalLine hG (Complex.I • differential X (Coord Λ.dim) K.subtype x)
  obtain ⟨c,cz,ci,ce⟩ :=
    quotient_ray X (Coord Λ.dim) K W hπ hs h hinv hi hJ hm 1 x f h0 ha ht hd
  refine ⟨_,inclusion_mem X hG K hk hi x,f 1,hg,?_⟩
  let u := GeodesicallyComplete.init o (quotientFrame X (Coord Λ.dim) K W 1 x)
  have hvf := (contMDiff_geodesicSpray h hn.symm hn.pos hn.smooth).of_le
    (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hc := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    hvf ci (C.integral u) (cz.trans (C.start u).symm)
  have he := ce 1
  rw [one_mul] at he
  exact he.symm.trans ((congrArg (fun t : TangentBundle 𝓘(ℝ,W) (G ⧸ K) => t.1)
    (congrFun hc 1)).trans hv)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end
