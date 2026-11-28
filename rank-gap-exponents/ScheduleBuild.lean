import Width

namespace BoundedRank.Calendar.Parameters
variable (p : Parameters)

noncomputable def schedule : Schedule where
  toStageData := p.data
  p_pos := fun _ => pow_pos (by decide : 0 < 2) _
  q_pos := fun _ => Nat.mul_pos (by decide) (pow_pos (by have := p.H_large; omega : 0 < p.H) _)
  d_pos := p.d_pos
  e_pos := p.e_pos
  d_odd := fun k => (p.d_cop_small k).1.odd_of_right
  e_three := fun k => (p.e_cop_small k).2
  p_next := p.two_next
  q_next := p.q_next
  three_dvd_q := fun _ => dvd_mul_right ..
  modulus_pos := fun v => ProductBasis.pos _
  grid_pos := p.grid_pos
  balanced := fun k _ => p.balanced k
  PQ_cop_all := p.PQ_cop_all
  aux_coprime := fun k _ => p.aux_coprime k
  grid_dvd := fun k _ => p.grid_dvd k
  grid_wide := fun k _ => p.grid_wide k
  sum_spec := p.sum_spec
  BX_pos := p.BX_pos
  X_growth := p.X_growth
  X_step := p.X_step
  refineQ := p.refineQ
  refineP := p.refineP

end BoundedRank.Calendar.Parameters
