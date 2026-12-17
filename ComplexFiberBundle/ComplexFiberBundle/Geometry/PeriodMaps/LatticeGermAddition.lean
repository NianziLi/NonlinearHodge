import ComplexFiberBundle.Geometry.PeriodMaps.AbelianDirectImageGerm
import ComplexFiberBundle.Geometry.PeriodMaps.RelativeHodgeKernel

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  {V : Opens S} {s : S}

private def latticeOpen (p : Products f) (hs : s ∈ V)
    (a : HOne (invCoeff f integerGerms integerCoordinates) (preOpen p.cont V)) : lattice p s :=
  openGerm p.cont _ V a hs

private theorem latticeOpenSum (p : Products f) (hs : s ∈ V)
    (a b : HOne (invCoeff f integerGerms integerCoordinates) (preOpen p.cont V)) :
    latticeOpen p hs (classSum a b) = latticeOpen p hs a + latticeOpen p hs b := by
  refine Quot.inductionOn a ?_
  intro u
  refine Quot.inductionOn b ?_
  intro v
  have h : Mixed p.cont integerCoordinates 1 1
       (openGerm p.cont _ V (clQ u) hs) (openGerm p.cont _ V (clQ v) hs)
       (openGerm p.cont _ V (clQ (codeSum u v)) hs) := by
    refine ⟨V,hs,fun _ => 1,fun _ => 1,fun _ _ => ⟨1,rfl⟩,fun _ _ => ⟨1,rfl⟩,
      u,v,codeSum u v,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro i
    funext j
    simp [codeSum,mixFn]
  have e := (mixed_actual p integerGerms_local integerCoordinates integral_ring s 1 1 _ _ _).mp h
  let : Module ℤ (lattice p s) := rOneModule p integerGerms_local integerCoordinates s
  exact e.trans (congrArg₂ (fun a b : lattice p s => a + b)
    (one_smul ℤ (latticeOpen p hs (clQ u))) (one_smul ℤ (latticeOpen p hs (clQ v))))

/-- The integral lattice addition agrees with that of the neighborhood
colimit, including for arbitrary compact product fibers. -/
def latticeAbEquiv (p : Products f) (s : S) :
    lattice p s ≃+ abGerm p.cont (invCoeff f integerGerms integerCoordinates) s where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' x y := by
    let a : abGerm p.cont (invCoeff f integerGerms integerCoordinates) s := x
    let b : abGerm p.cont (invCoeff f integerGerms integerCoordinates) s := y
    obtain ⟨V,hs,u,v,hx,hy⟩ := abGerm.exists_pair a b
    change x = latticeOpen p hs u at hx
    change y = latticeOpen p hs v at hy
    rw [hx,hy,← latticeOpenSum p hs u v]
    exact openGerm_add p.cont u v hs

variable (E D : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)

/-- On holomorphic cohomology the additive structure underlying the
analytic stalk module agrees with the intrinsic abelian group. -/
def oxAbEquiv (s : S) : oxGerm E D hf s ≃+ abGerm hf.continuous (oxCoeff D X) s where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' x y := by
    obtain ⟨u,hu⟩ := oxGerm.has x
    obtain ⟨v,hv⟩ := oxGerm.has y
    let a : abGerm hf.continuous (oxCoeff D X) s := x
    let b : abGerm hf.continuous (oxCoeff D X) s := y
    let c : abGerm hf.continuous (oxCoeff D X) s := x+y
    have ha : abGerm.Has a u := hu
    have hb : abGerm.Has b v := hv
    have hc : abGerm.Has c (u+v) := hu.add hv
    exact hc.eq (ha.add hb) rfl

theorem mapIntToOx_add (p : Products f) (s : S) (x y : lattice p s) :
    mapIntToOx E D hf p s (x+y) = mapIntToOx E D hf p s x + mapIntToOx E D hf p s y := by
  apply (oxAbEquiv E D hf s).injective
  rw [map_add]
  let m := mapAbGerm (integerToOx D p.cont) p.cont s
  change m (latticeAbEquiv p s (x+y)) = m (latticeAbEquiv p s x) + m (latticeAbEquiv p s y)
  rw [map_add,map_add]

def intOxHom (p : Products f) (s : S) : lattice p s →+ oxGerm E D hf s :=
  AddMonoidHom.mk' (mapIntToOx E D hf p s) (mapIntToOx_add E D hf p s)

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
