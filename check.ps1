$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    lake build
    if ($LASTEXITCODE) { throw 'Lake build failed' }
    $output = lake env lean Audit.lean
    if ($LASTEXITCODE) { throw 'Lean audit failed' }
    function Get-AxiomRows([string]$report) {
        $items = [regex]::Matches($report, "'([^']+)' depends on axioms: \[([^\]]*)\]")
        foreach ($item in $items) {
            $deps = $item.Groups[2].Value -split ',' | ForEach-Object { $_.Trim() } | Sort-Object
            if ($deps -contains 'sorryAx') { throw 'Unexpected sorryAx' }
            $item.Groups[1].Value + ' ' + ($deps -join ' ')
        }
    }
    $expected = @(Get-Content KernelAudit.txt | Where-Object { $_ -like 'Hardy.*' })
    $actual = @(Get-AxiomRows ($output -join "`n"))
    if ($actual.Count -ne 291 -or $expected.Count -ne 291 -or (Compare-Object $actual $expected)) {
        throw 'Dependency inventory differs from KernelAudit.txt'
    }
    Write-Output 'All 291 dependency lists agree.'
} finally {
    Pop-Location
}
